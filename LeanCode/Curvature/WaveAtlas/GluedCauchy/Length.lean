import Curvature.WaveAtlas.CausalClock
import Curvature.Harmonic.CompactBalls

/-!
# The spatial projection of a curve in clock time

For Lemma 132.10, control the length on each actual closed
piece, using the ordinary derivative only in the open interval.
The bound adds across a subdivision by the triangle inequality.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal NNReal Manifold ContDiff Topology Real
noncomputable section

namespace Curvature.Causal
open Harmonic (X)

local notation "S" => 𝓘(ℝ,X)
local notation "R" => 𝓘(ℝ,ℝ)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M}
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] {g₀ : BilinearField S Y}
    {c V : ℝ} {a b : ℝ} {D : Time.Domain} {γ : ℝ → M}
    {t : M → ℝ} {x : M → Y}
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

def SpeedBound (I : ModelWithCorners ℝ E H) (g : BilinearField I M) (t : M → ℝ)
    (g₀ : BilinearField S Y) (x : M → Y) (V : ℝ) : Prop :=
  ∀ p : M, ∀ v : TangentSpace I p, Future I g (normal I g t) p v →
    let w := mfderiv I S x p v
    √(g₀ (x p) w w) ≤ V * mvfderiv I t p v

variable (hg : IsRiemannian S g₀) (hx : ContMDiff I S 1 x) (ht : ContMDiff I R 1 t)
    (hb : SpeedBound I g t g₀ x V)

include hx ht hb

theorem Piece.speed_bound (h : Piece I g (normal I g t) γ a b)
    (he : EqOn (t ∘ γ) id (Icc a b)) {u : ℝ} (hu : u ∈ Ioo a b) :
    hg.speed (x ∘ γ) u ≤ V := by
  have hm := Icc_mem_nhds hu.1 hu.2
  have ha := h.smooth.mdifferentiableOn (by simp) u (Ioo_subset_Icc_self hu)
  have hc := ha.mdifferentiableAt hm
  have hf := h.tangent u (Ioo_subset_Icc_self hu)
  rw [mfderivWithin_of_mem_nhds hm] at hf
  have hd := hb _ _ hf
  have hh : mvfderiv I t (γ u) (mfderiv R I γ u 1) = 1 := by
    have hu' : t ∘ γ =ᶠ[𝓝 u] id := Filter.mem_of_superset hm fun _ hz => he hz
    have hcomp := mfderiv_comp u (ht.mdifferentiable (by simp) _) hc
    rw [mfderiv_eq_fderiv] at hcomp
    have hh : deriv (t ∘ γ) u = 1 := hu'.deriv_eq.trans (deriv_id u)
    rw [deriv,hcomp] at hh
    exact hh
  rw [hg.speed_eq,mfderiv_comp_apply u (hx.mdifferentiable (by simp) _) hc]
  simpa only [hh,mul_one,Function.comp_apply] using! hd

theorem Piece.distance_bound (h : Piece I g (normal I g t) γ a b)
    (he : EqOn (t ∘ γ) id (Icc a b)) :
    hg.edist (x (γ a)) (x (γ b)) ≤ ENNReal.ofReal V * ENNReal.ofReal (b-a) := by
  have hs := hx.comp_contMDiffOn h.smooth
  refine (hg.edist_le_elength h.lt.le hs).trans ?_
  rw [hg.elength_eq,← restrict_Ioo_eq_restrict_Icc,← Real.volume_Ioo,← setLIntegral_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  exact ENNReal.ofReal_le_ofReal (h.speed_bound hg hx ht hb he hu)

theorem Pieces.distance_bound (h : Pieces I g (normal I g t) γ a b)
    (he : EqOn (t ∘ γ) id (Icc a b)) :
    hg.edist (x (γ a)) (x (γ b)) ≤ ENNReal.ofReal V * ENNReal.ofReal (b-a) := by
  induction h with
  | single h => exact h.distance_bound hg hx ht hb he
  | @append a b c h₁ h₂ ih₁ ih₂ =>
    have hl := ih₁ (he.mono (Icc_subset_Icc le_rfl h₂.lt.le))
    have hr := ih₂ (he.mono (Icc_subset_Icc h₁.lt.le le_rfl))
    refine (hg.edist_triangle _ (x (γ b)) _).trans ((add_le_add hl hr).trans_eq ?_)
    rw [← mul_add,← ENNReal.ofReal_add (sub_nonneg.mpr h₁.lt.le) (sub_nonneg.mpr h₂.lt.le)]
    congr 2
    ring

theorem Curve.distance_bound [T2Space Y] (h : Curve I g (normal I g t) D γ)
    (he : ∀ u ∈ D.carrier, t (γ u) = u) (u v : D) :
    hg.edist (x (γ u)) (x (γ v)) ≤ ENNReal.ofReal V * edist u v := by
  have hb' (r s : D) (hrs : r < s) :
      hg.edist (x (γ r)) (x (γ s)) ≤ ENNReal.ofReal V * edist r s := by
    have hp := h.pieces _ r.property _ s.property hrs
    have hm : EqOn (t ∘ γ) id (Icc r.val s.val) :=
      fun z hz => he z (D.connected.out r.property s.property hz)
    change _ ≤ _ * edist r.val s.val
    rw [edist_dist,Real.dist_eq,abs_sub_comm,abs_of_pos (sub_pos.mpr (show r.val < s.val from hrs))]
    exact hp.distance_bound hg hx ht hb hm
  rcases lt_trichotomy u v with h|rfl|h
  · exact hb' _ _ h
  · letI := hg.emetric
    change edist (x (γ u)) (x (γ u)) ≤ _
    simp
  · rw [hg.edist_comm,edist_comm]
    exact hb' _ _ h

end Curvature.Causal
