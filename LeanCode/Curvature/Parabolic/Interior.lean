import Curvature.Parabolic.Interior.Contact

/-!
# A uniform bound for the next spatial derivative

Lemma 21.22 (`st:fd023-2:buffer-hessian`). Both constants
are chosen before the array space, the centre, the size, the
flag and the fields. In particular with flag zero no additional
smallness condition on η is needed.
-/

open Filter Metric Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Parabolic.Interior
open Graph (Plane)
universe u

theorem estimate {r R K : ℝ} (hr : 0 < r) (hrR : r < R) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ ∈ Ioc (0:ℝ) 1,
      ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        {z : Event} {η σ : ℝ} {P : Event → E} {A : Event → RicciCoordinates.Mat 2}
        {V : Event → Plane}, Test z R K η σ P A V → σ*η ≤ δ →
          ∀ x ∈ Q z r, ‖D P x‖ ≤ C*η := by
  obtain ⟨B,hB,hc⟩ := cutoff hr hrR
  have hk := zero_lt_one.trans_le hK
  have hroot : 0 < rootCost K B := by
    have hh := cost_pos hK hB
    unfold rootCost
    positivity
  refine ⟨2*K*rootCost K B,by positivity,threshold K B,threshold_mem hK hB,?_⟩
  intro E _ _ z η σ P A V h hδ
  obtain ⟨ψ,c⟩ := hc z
  obtain ⟨M,hM,hm,x,hx,he⟩ := h.contact hK c (hr.trans hrR).le
  have hb : M ≤ rootCost K B ^ 2 := by
    rcases hM.eq_or_lt with hh | hh
    · exact hh.symm.trans_le (sq_nonneg _)
    · exact h.at_contact hK hB c hδ hh hx hm he
  intro y hy
  have hy' := subset z hr.le hrR.le hy
  have hh := hm y hy'
  rw [c.one _ hy,one_pow,one_mul] at hh
  have hη := h.pos
  apply le_of_sq_le_sq _ (by positivity)
  refine hh.trans ((mul_le_mul hb (h.q_bounds hK hy').2 (h.q_pos hK hy').le
    (sq_nonneg _)).trans ?_)
  nlinarith only [sq_nonneg (rootCost K B * K * η)]

end Curvature.Parabolic.Interior
