import OMAStatements.S_mo_251479

theorem OMA.solution : type_of% @OMA.S_mo_251479.main := by
  intro n E _ _ T p U V C K hU hV _ hK hmaps _ hTdiff hTbound hpdiff hpbound x δ hx hxd
  have hT : ‖T (x + δ) - T x‖ ≤ C * ‖δ‖ := by
    simpa [add_sub_cancel_left] using
      hU.norm_image_sub_le_of_norm_fderiv_le hTdiff hTbound hx hxd
  have hp : ‖p (T (x + δ)) - p (T x)‖ ≤ K * ‖T (x + δ) - T x‖ :=
    hV.norm_image_sub_le_of_norm_fderiv_le hpdiff hpbound (hmaps hx) (hmaps hxd)
  calc
    ‖p (T (x + δ)) - p (T x)‖ ≤ K * ‖T (x + δ) - T x‖ := hp
    _ ≤ K * (C * ‖δ‖) := mul_le_mul_of_nonneg_left hT hK
    _ = K * C * ‖δ‖ := (mul_assoc K C ‖δ‖).symm
