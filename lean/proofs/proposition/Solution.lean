-- trureturing-ref: 4ba5dfd8a2eae1889efb6c6b05417ce6d8e3ef83
import Target
import D5.S3.Combinatorics.Graph.Barbell.DetourDistance

theorem wishpool_solution : wishpool_target_prop := by
  intro d L hd hL
  exact AlsinaiAhmed.Barbell.lower_detour_different_distance d L hd hL
