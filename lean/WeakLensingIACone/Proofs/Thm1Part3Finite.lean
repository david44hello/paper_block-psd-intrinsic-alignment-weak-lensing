-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WeakLensingIACone.Defs.Thm1
import WeakLensingIACone.Proofs.Thm2Attain

/-! Finite conic combinations form the special case with only B columns. -/
public section
namespace WeakLensingIACone
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {K : Type*} [Fintype K]

theorem finite_cone_nearest (w : K → E) (v : E) : ∃ p, IsProjOnto (finCone w) v p := by
  have heq : Two.fit (fun _ => 0) (fun _ => 0) w 1 = finCone w := by
    ext u
    constructor
    · rintro ⟨x, y, z, h, rfl⟩
      exact ⟨z, fun b => (h b).2, by simp [pred2, coneComb]⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨fun _ => 0, fun _ => 0, z, by simp [hz], by simp [pred2, coneComb]⟩
  unfold IsProjOnto
  rw [← heq]
  exact Two.primal_min _ _ _ one_pos v

theorem finite_cone_closed (w : K → E) : IsClosed (finCone w) := by
  apply isClosed_of_closure_subset
  intro v hv
  obtain ⟨p, hp, hmin⟩ := finite_cone_nearest w v
  have hh : ‖v-p‖ ≤ ‖v-v‖ := closure_minimal (t := {x | ‖v-p‖ ≤ ‖v-x‖})
    (fun y hy => hmin y hy) (isClosed_le continuous_const
      (continuous_const.sub continuous_id).norm) hv
  rw [sub_self, norm_zero] at hh
  have he : v = p := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hh (norm_nonneg _)))
  exact he.symm ▸ hp

end WeakLensingIACone

