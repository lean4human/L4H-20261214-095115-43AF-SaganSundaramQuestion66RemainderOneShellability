import Target
import SaganShellability.Finish

theorem wishpool_solution : wishpool_target_prop := fun _ _ hd =>
  SaganSundaram.partition_shellable hd
