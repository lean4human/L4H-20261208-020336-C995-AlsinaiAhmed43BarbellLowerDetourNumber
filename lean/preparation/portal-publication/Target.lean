import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod

/-- The nonattachment vertices of the left clique, the bridge, and the nonattachment vertices
of the right clique, respectively. -/
abbrev BarbellProblem43.Vertex (d L : ℕ) := Fin d ⊕ (Fin (L + 1) ⊕ Fin d)

open BarbellProblem43

/-- The two cliques have order `d + 1` and are joined by a bridge of `L` edges. -/
def BarbellProblem43.barbell (d L : ℕ) : SimpleGraph (Vertex d L) where
  Adj x y := match x, y with
    | .inl a, .inl b => a ≠ b
    | .inl _, .inr (.inl j) | .inr (.inl j), .inl _ => j.val = 0
    | .inr (.inl i), .inr (.inl j) => i.val + 1 = j.val ∨ j.val + 1 = i.val
    | .inr (.inr _), .inr (.inl j) | .inr (.inl j), .inr (.inr _) => j.val = L
    | .inr (.inr a), .inr (.inr b) => a ≠ b
    | _, _ => False
  symm.symm := by
    rintro (a | a | a) (b | b | b) <;>
      first | exact fun h => h | exact Ne.symm | exact Or.symm
  loopless.irrefl := by
    rintro (a | a | a)
    · exact fun h => h rfl
    · change ¬ (a.val + 1 = a.val ∨ a.val + 1 = a.val)
      omega
    · exact fun h => h rfl

/-- Edge lengths of native simple walks between the two vertices. -/
def BarbellProblem43.pathLengths {d L : ℕ} (x y : Vertex d L) : Set ℕ :=
  {r | ∃ p : (barbell d L).Walk x y, p.IsPath ∧ p.length = r}

/-- The greatest native simple-walk length between the two vertices. -/
noncomputable def BarbellProblem43.detourDistance {d L : ℕ} (x y : Vertex d L) : ℕ :=
  sSup (pathLengths x y)

/-- A nonempty proper set whose distinct vertices have different detour distances
from every outside vertex. -/
def BarbellProblem43.IsDDD {d L : ℕ} (S : Finset (Vertex d L)) : Prop :=
  S.Nonempty ∧ S ≠ Finset.univ ∧
    ∀ w ∉ S, ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      detourDistance w x ≠ detourDistance w y

/-- The orders of detour different-distance sets maximal under inclusion. -/
def BarbellProblem43.maximalOrders (d L : ℕ) : Set ℕ :=
  {r | ∃ S : Finset (Vertex d L), Maximal IsDDD S ∧ S.card = r}

/-- The empty set, singletons, and positive odd-step progressions in the bridge interval. -/
def BarbellProblem43.bridgePointSets (L : ℕ) : Finset (Finset ℕ) :=
  let starts := Finset.range (L + 1)
  let indices := starts.product (starts.product starts)
  insert ∅ ((starts.image fun a => {a}) ∪
    ((indices.filter fun t =>
        t.2.1 % 2 = 1 ∧ 1 ≤ t.2.2 ∧ t.1 + t.2.1 * t.2.2 ≤ L).image
      fun t => (Finset.range (t.2.2 + 1)).image fun i => t.1 + t.2.1 * i))

/-- A bridge set with the selected side labels adjoined. -/
def BarbellProblem43.withSides (d L : ℕ) (T : Finset ℕ) (left right : Bool) : Finset ℤ :=
  (T.image fun i : ℕ => (i : ℤ)) ∪
    (if left then {-(d : ℤ)} else ∅) ∪
    (if right then {(L : ℤ) + d} else ∅)

/-- The two side labels and all integer bridge coordinates. -/
def BarbellProblem43.labels (d L : ℕ) : Finset ℤ :=
  insert (-(d : ℤ)) (insert ((L : ℤ) + d) (Finset.Icc 0 (L : ℤ)))

/-- Nonemptiness, the two endpoint exclusions, and closure under integral bridge midpoints. -/
def BarbellProblem43.admissible (d L : ℕ) (S : Finset ℤ) : Prop :=
  S.Nonempty ∧
  (-(d : ℤ) ∈ S → 0 ∉ S) ∧
  ((L : ℤ) + d ∈ S → (L : ℤ) ∉ S) ∧
  ∀ x ∈ labels d L, ∀ y ∈ labels d L,
    x ∈ S → y ∈ S → ∀ k ∈ Finset.Icc (0 : ℤ) L, 2 * k = x + y → k ∈ S

/-- The arithmetic tests quantify over finite sets of labels and midpoints. -/
instance BarbellProblem43.admissibleDecidable (d L : ℕ) : DecidablePred (admissible d L) := by
  intro S
  unfold admissible
  infer_instance

/-- All generated label sets satisfying the arithmetic admissibility conditions. -/
def BarbellProblem43.candidates (d L : ℕ) : Finset (Finset ℤ) :=
  ((bridgePointSets L).biUnion fun T =>
    {withSides d L T false false, withSides d L T false true,
     withSides d L T true false, withSides d L T true true}).filter (admissible d L)

/-- The admissible candidates with no strict candidate superset. -/
def BarbellProblem43.maximalCandidates (d L : ℕ) : Finset (Finset ℤ) :=
  (candidates d L).filter fun S =>
    ((candidates d L).filter fun T => S ⊆ T ∧ S ≠ T) = ∅

/-- Cardinalities of inclusion-maximal arithmetic candidates. -/
def BarbellProblem43.candidateOrders (d L : ℕ) : Finset ℕ :=
  (maximalCandidates d L).image Finset.card

/-- Minimum of the finite order set, with zero as the default for an empty order set. -/
def BarbellProblem43.arithmeticNumber (d L : ℕ) : ℕ :=
  if h : (candidateOrders d L).Nonempty then (candidateOrders d L).min' h else 0

/-- The computed minimum is attained by an inclusion-maximal native DDD set
and bounds the cardinality of every such set from below. -/
def wishpool_target_prop : Prop :=
  ∀ d L : ℕ, 2 ≤ d → 1 ≤ L → IsLeast (maximalOrders d L) (arithmeticNumber d L)
