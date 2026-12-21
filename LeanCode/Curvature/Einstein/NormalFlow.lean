import Curvature.Einstein.NormalFlow.Differential

/-!
# Flow of the normal time field in a wave chart

Lemma 27.46 (`st:einstein-c:flow`). The time radius applies in both
directions. The inverse follows the same flow back to time zero.
The full spatial domain needs no hypothesis on labels near infinity.
-/

open Filter Module Set Metric
open scoped ENNReal Matrix.Norms.L2Operator ContDiff Topology Real
noncomputable section

namespace Curvature.Einstein.NormalFlow
open Sobolev (axis)
open CanonicalSlab (metric_pair)

namespace Setting

variable {L T δ s t : ℝ} {U : Set SpatialVector} {g : X → Sym 4}
    {x : SpatialVector} {p : Base} {z : X} (P : Setting L T U g)

include P

theorem curve (hδ : 0 < δ) (hx : x ∈ eroded U δ) :
    let I := Ioo (-(radius L T δ)) (radius L T δ)
    let y := fun t => Y T U g (t,x)
    ContDiffOn ℝ ∞ y I ∧ MapsTo y I U ∧ y 0 = x ∧
      (∀ t ∈ I, HasDerivAt y (W g (t,y t)) t ∧ ‖y t - x‖ ≤ L^2 * |t|) ∧
      ∀ w : ℝ → SpatialVector, MapsTo w I U → w 0 = x →
        (∀ t ∈ I, HasDerivAt w (W g (t,w t)) t) → EqOn y w I := by
  refine ⟨(P.smooth_Y δ).comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ ht => ⟨ht,hx⟩),
    fun t ht => (point_mem.mp (P.Z_mem (p := (t,x)) ⟨ht,hx⟩)).2,
    P.initial (eroded_subset _ _ hx),fun t ht => ⟨P.Y_derivative (p := (t,x)) ⟨ht,hx⟩,
      P.Y_displacement (p := (t,x)) ⟨ht,hx⟩⟩,fun _ => P.curve_unique hδ⟩

theorem radius_full : radius L T (L^2*T) = T := by
  rw [radius,mul_comm (L^2),mul_div_cancel_right₀ _ (sq_pos_of_pos P.positive).ne',min_self]

end Setting

theorem full {L T : ℝ} {g : X → Sym 4} (P : Setting L T univ g) :
    source L T (L^2*T) univ = box T univ ∧
    target L T (L^2*T) univ g = slab T univ ∧
    Z T univ g '' box T univ = slab T univ ∧
    ContDiffOn ℝ ∞ (Y T univ g) (box T univ) ∧
    ContDiffOn ℝ ∞ (inverse T univ g) (slab T univ) := by
  have hs : source L T (L^2*T) univ = box T univ := by rw [source,eroded_univ,P.radius_full]
  have ht : target L T (L^2*T) univ g = slab T univ := by
    refine Subset.antisymm (Setting.target_sub _) ?_
    have hc := P.covers (L^2*T)
    rw [P.radius_full,eroded_univ,P.image_eq] at hc
    exact hc
  exact ⟨hs,ht,by rw [← hs,P.image_eq,ht],hs ▸ P.smooth_Y _,ht ▸ P.smooth_inverse _⟩

/-- The coefficient region and constants in the stated Λ convention. -/
theorem normal_flow {Λ T δ : ℝ} {U : Set SpatialVector} {g : X → Sym 4}
    (hΛ : 1 ≤ Λ) (hT : 0 < T) (hU : IsOpen U)
    (hg : ContDiffOn ℝ ∞ g (slab T U)) (hm : MapsTo g (slab T U) (canonicalSet (2*Λ)))
    (hδ : 0 < δ) :
    let c := 4*Λ^2
    let a := min T (δ/c)
    let A := box a (eroded U δ)
    (∀ z ∈ slab T U, V g z = lapse g z • normal g z ∧ V g z 0 = 1 ∧
      ‖spacePart (V g z)‖ ≤ c ∧ metric g z (normal g z) (normal g z) = -1 ∧
      metric g z (axis 0) (normal g z) < 0) ∧
    (∀ x ∈ eroded U δ,
      let I := Ioo (-a) a
      let y := fun t => Y T U g (t,x)
      ContDiffOn ℝ ∞ y I ∧ MapsTo y I U ∧ y 0 = x ∧
        (∀ t ∈ I, HasDerivAt y (W g (t,y t)) t ∧ ‖y t - x‖ ≤ c * |t|) ∧
        ∀ w : ℝ → SpatialVector, MapsTo w I U → w 0 = x →
          (∀ t ∈ I, HasDerivAt w (W g (t,w t)) t) → EqOn y w I) ∧
    (∃ e : OpenPartialHomeomorph Base X,
      e.toFun = Z T U g ∧ e.invFun = inverse T U g ∧ e.source = A ∧
      slab a (eroded U (2*δ)) ⊆ e.target ∧ e.target ⊆ slab T U ∧
      ContDiffOn ℝ ∞ e.toFun e.source ∧ ContDiffOn ℝ ∞ e.invFun e.target) ∧
    ∀ p ∈ A, fderiv ℝ (Z T U g) p (1,0) = V g (Z T U g p) ∧
      ∀ u v : Base, metric g (Z T U g p) (fderiv ℝ (Z T U g) p u) (fderiv ℝ (Z T U g) p v) =
        -(lapse g (Z T U g p)) ^ 2 * u.1 * v.1 + sliceMetric T U g p u.2 v.2 := by
  let P : Setting (2*Λ) T U g := ⟨by linarith,hT,hU,hg,hm⟩
  have hc : 4*Λ^2 = (2*Λ)^2 := by ring
  dsimp only
  rw [hc]
  have hh := P.covers δ
  rw [P.image_eq] at hh
  exact ⟨fun _ hz => ⟨P.V_eq hz,P.V_time hz,(spacePart_le _).trans (P.speed hz),
    P.normal_unit hz,P.normal_future hz⟩,fun _ hx => P.curve hδ hx,
    ⟨P.chart δ,rfl,rfl,rfl,hh,Setting.target_sub _,P.smooth_Z _,P.smooth_inverse _⟩,
    fun _ hp => ⟨P.Z_column hp,P.block_metric hp⟩⟩

end Curvature.Einstein.NormalFlow
