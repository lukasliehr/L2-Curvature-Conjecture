import Curvature.Graph.Heights.Translation.Bilinear
import Curvature.Graph.Heights.Translation.Strong

/-!
# Comparing the three norms of a translated increment

Only the ordinary L⁴ translation errors and two scalar multiples
of the original derivative norms occur. This gives both a common
bound and convergence from the same estimate.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Graph.Heights.Ball
open WaveAtlas (Layout Selection CollarParameters)
open Labels (Index label working)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    {p : CollarParameters} {E : Layout Y p.r p.R p.N} {S : Selection p E} {i : Index S}
    (P : Ball S i) {h x : X}

set_option backward.isDefEq.respectTransparency false

namespace Slots

variable {U V W : Type*} [NormedAddCommGroup U] [NormedAddCommGroup V] [NormedAddCommGroup W]
    {μ : Measure X} {u : X → U} {v : X → V} {w : X → W}

def term (a : ℝ) (u : X → U) (x : X) := a * ‖u x‖

theorem term_m (hu : MemLp u 4 μ) (a : ℝ) : AEStronglyMeasurable (term a u) μ :=
  aestronglyMeasurable_const.mul hu.1.norm

theorem term_bound (u : X → U) (μ : Measure X) {a : ℝ} (ha : 0 ≤ a) :
    eLpNorm (term a u) 4 μ ≤ ENNReal.ofReal a * eLpNorm u 4 μ :=
  eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x => by
    rw [term,Real.norm_of_nonneg (by positivity)]) _

theorem two {f : X → W} (hu : MemLp u 4 μ) (hv : MemLp v 4 μ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : ∀ᵐ x ∂μ, ‖f x‖ ≤ a * ‖u x‖ + b * ‖v x‖) :
    eLpNorm f 4 μ ≤ ENNReal.ofReal a * eLpNorm u 4 μ + ENNReal.ofReal b * eLpNorm v 4 μ := by
  refine le_trans (eLpNorm_mono_ae (g := term a u + term b v)
    (he.mono fun _ hx => hx.trans (Real.le_norm_self _))) ?_
  exact (eLpNorm_add_le (term_m hu a) (term_m hv b) (by norm_num)).trans
    (add_le_add (term_bound u μ ha) (term_bound v μ hb))

theorem three {f : X → V} (hu : MemLp u 4 μ) (hv : MemLp v 4 μ) (hw : MemLp w 4 μ)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (he : ∀ x, ‖f x‖ ≤ a * ‖u x‖ + b * ‖v x‖ + c * ‖w x‖) :
    eLpNorm f 4 μ ≤ ENNReal.ofReal a * eLpNorm u 4 μ + ENNReal.ofReal b * eLpNorm v 4 μ +
      ENNReal.ofReal c * eLpNorm w 4 μ := by
  have hm := (term_m hu a).add (term_m hv b)
  refine le_trans (eLpNorm_mono (g := term a u + term b v + term c w)
    (fun x => (he x).trans (Real.le_norm_self _))) ?_
  exact (eLpNorm_add_le hm (term_m hw c) (by norm_num)).trans
    (add_le_add ((eLpNorm_add_le (term_m hu a) (term_m hv b) (by norm_num)).trans
      (add_le_add (term_bound u μ ha) (term_bound v μ hb))) (term_bound w μ hc))

end Slots

variable {f : X → ℝ} {A : X → Slope} {H : X → Hess}

theorem first_size (hh : P.small h) (hf : ContDiffOn ℝ 1 f P.O)
    (hA : MemLp (fderiv ℝ f) 4 P.μ) :
    eLpNorm (fderiv ℝ (P.increment h f)) 4 P.μ ≤
      2 * eLpNorm (fderiv ℝ f ∘ P.move h - fderiv ℝ f) 4 P.μ +
      ENNReal.ofReal (‖h‖ * P.Dη) * eLpNorm (fderiv ℝ f) 4 P.μ := by
  have hh' : MemLp (fderiv ℝ f ∘ P.move h - fderiv ℝ f) 4 P.μ := (P.move_pull hh hA).1.sub hA
  refine le_trans (Slots.two hh' hA (by norm_num : (0:ℝ) ≤ 2)
    (mul_nonneg (norm_nonneg h) P.Dη_nonneg) (f := fderiv ℝ (P.increment h f)) ?_) ?_
  · filter_upwards [ae_restrict_mem P.O.isOpen.measurableSet] with x hx
    rw [P.increment_deriv hh hf hx]
    exact P.movedFirst_error hh _ x
  · rw [ENNReal.ofReal_ofNat]

private theorem composition_size {U V : Type*} [NormedAddCommGroup U] [NormedAddCommGroup V]
    {A : X → U} {H F : X → V} (hh : P.small h) (hA : MemLp A 4 P.μ) (hH : MemLp H 4 P.μ)
    (hB : ∀ x, ‖F x‖ ≤ 4 * ‖(H ∘ P.move h - H) x‖ +
      (3 * (‖h‖ * P.Dη)) * ‖H x‖ + (‖h‖ * P.Hη) * ‖(A ∘ P.move h) x‖) :
    eLpNorm F 4 P.μ ≤
      4 * eLpNorm (H ∘ P.move h - H) 4 P.μ +
      ENNReal.ofReal (3*(‖h‖ * P.Dη)) * eLpNorm H 4 P.μ +
      ENNReal.ofReal (‖h‖ * P.Hη) * (pullCost * eLpNorm A 4 P.μ) := by
  have hd := P.Dη_nonneg
  have he := P.Hη_nonneg
  obtain ⟨hm,hb⟩ := P.move_pull hh hA
  have hh' : MemLp (H ∘ P.move h - H) 4 P.μ := (P.move_pull hh hH).1.sub hH
  have h₁ := Slots.three hh' hH hm
    (by norm_num : (0:ℝ) ≤ 4) (by positivity : 0 ≤ 3*(‖h‖ * P.Dη))
    (mul_nonneg (norm_nonneg h) he) hB
  rw [ENNReal.ofReal_ofNat] at h₁
  exact h₁.trans (add_le_add le_rfl (mul_le_mul_right hb _))

theorem second_size (hh : P.small h) (hA : MemLp A 4 P.μ) (hH : MemLp H 4 P.μ) :
    eLpNorm (P.movedSecond h A H - H) 4 P.μ ≤
      4 * eLpNorm (H ∘ P.move h - H) 4 P.μ +
      ENNReal.ofReal (3*(‖h‖ * P.Dη)) * eLpNorm H 4 P.μ +
      ENNReal.ofReal (‖h‖ * P.Hη) * (pullCost * eLpNorm A 4 P.μ) := by
  exact P.composition_size hh hA hH (F := P.movedSecond h A H - H) (P.movedSecond_error hh A H)

end Curvature.Graph.Heights.Ball
