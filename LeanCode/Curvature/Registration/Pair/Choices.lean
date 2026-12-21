import Curvature.Registration.Registered
import Curvature.Registration.WindowLow
import Curvature.Registration.ReversedPrefix
import Curvature.Registration.EndModel
import Curvature.Einstein.EndWaves

/-!
# Choices for the two orders of comparison

For `st:fd217-1:registration`, first fix a compact set of labels and
one pair of numerical bounds for all exterior models. The same model
and label chart at a centre are used for both developments. The final
time width is chosen using the two integrated lapse lower bounds.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.WaveHit
open Harmonic (X)
open Temporal (Leaf)
open Scalar (Target)
open Einstein.Cap (Half)

local notation "S" => 𝓘(ℝ,X)
local notation "I" => (𝓡∂ 4)

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']
    [ChartedSpace Half M] [ChartedSpace Half M']
    [IsManifold I ∞ M] [IsManifold I ∞ M']
    [T2Space M] [SecondCountableTopology M] [T2Space M'] [SecondCountableTopology M']
    {D : MaximalData} {J J' : Time.Forward} {g : BilinearField I M} {g' : BilinearField I M'}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    {t' : M' → ℝ} {ι' : D.M → M'} {F' : ℝ × D.M → M'}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    [∀ s : J', ChartedSpace X (Leaf J'.toDomain t' s)]
    [∀ s : J', IsManifold S ∞ (Leaf J'.toDomain t' s)]
    (d : Development D I J g t ι F) (d' : Development D I J' g' t' ι' F')
    {a b w A B τ : ℝ}


theorem exterior_models (D : MaximalData) (haf : D.AsymptoticallyFlat) (hP : D.P 1 < ⊤) :
    ∃ (K : Set D.M) (τ B : ℝ), IsCompact K ∧ 0 < τ ∧ 1 ≤ B ∧
      ∀ x ∉ K, ∃ (G : Target → Chart.Form Target) (χ : OpenPartialHomeomorph D.M X),
        EndModel.Match D x τ B G χ := by
  obtain ⟨s,c,r,τ,d,B,hs,hK,hr,hτ,_,hB,hg,hw⟩ :=
    Einstein.EndWaves.waves D haf le_rfl hP
  have hc : IsCompact (Green.endCap c.y (r+8)) :=
    (Green.comparable_cores D.metric c.chart c.target hK D.complete hs.le c.one
      (fun y hy => c.elliptic y (c.target.ge hy)) (by linarith : s < r+8)).1
  refine ⟨_,τ,B,hc,hτ,hB,fun x hx => ?_⟩
  let R := max (r+20) (‖c.y x‖+8) + 1
  have h₁ : r+20 < R := (le_max_left _ _).trans_lt (lt_add_one _)
  have h₂ : ‖c.y x‖+8 < R := (le_max_right _ _).trans_lt (lt_add_one _)
  obtain ⟨g,hsol⟩ := hw R h₁
  exact ⟨_,EndModel.bridge D c hτ hr hg hx h₂ hsol⟩

include d in
theorem initial_bounds (hd : d.Smooth) (had : d.Admissible)
    (ha : 0 < a) (hj : Icc 0 a ⊆ J.carrier) :
    ∃ A : ℝ, 0 ≤ A ∧ (∀ p : M, t p ∈ Icc 0 a → lapse I g t p ≤ 1) ∧
      ∀ p : M, t p ∈ Icc 0 a →
        Real.sqrt (g p (d.normalAcceleration p) (d.normalAcceleration p)) ≤ A := by
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  obtain ⟨A,hA,hL,hg⟩ := d.window_low hd had ha hj
  exact ⟨A,hA,hL,d.normalAcceleration_bound hd hg⟩

include d in
theorem lower_rate (hb : 0 < b) (hj : Icc 0 b ⊆ J.carrier)
    (hu : ∀ p, t p ∈ Icc 0 b → lapse I g t p ≤ 1) :
    Tendsto (d.lapseDeficit b) (cocompact D.M) (𝓝 0) ∧
      ∃ L : ℝ, 0 < L ∧ L ≤ b/2 ∧ ∀ x, L ≤ ∫ v in Icc (0:ℝ) b, d.product.rate x v := by
  apply d.integrated_lapse hb hj
  intro v hv x
  apply hu
  rwa [d.product.level v (hj hv)]

include d d' in
theorem common_width (hb : 0 < b) (hj : Icc 0 b ⊆ J.carrier)
    (hj' : Icc 0 b ⊆ J'.carrier) (hu : ∀ p, t p ∈ Icc 0 b → lapse I g t p ≤ 1)
    (hu' : ∀ p, t' p ∈ Icc 0 b → lapse I g' t' p ≤ 1) :
    Tendsto (d.lapseDeficit b) (cocompact D.M) (𝓝 0) ∧
    Tendsto (d'.lapseDeficit b) (cocompact D.M) (𝓝 0) ∧
    ∃ w ∈ Ioo (0:ℝ) b, ∀ x : D.M, ∀ s ∈ Ioo (0:ℝ) w,
      (4*s < ∫ v in Icc (0:ℝ) b, d.product.rate x v) ∧
      (4*s < ∫ v in Icc (0:ℝ) b, d'.product.rate x v) := by
  obtain ⟨ht,L,hL,hbL,hl⟩ := lower_rate d hb hj hu
  obtain ⟨ht',L',hL',_,hl'⟩ := lower_rate d' hb hj' hu'
  have hm := min_le_left L L'
  have hn := min_le_right L L'
  refine ⟨ht,ht',min L L'/4,⟨by positivity,by linarith⟩,fun x s hs => ?_⟩
  exact ⟨lt_of_lt_of_le (by linarith [hs.2]) (hl x),
    lt_of_lt_of_le (by linarith [hs.2]) (hl' x)⟩

end Curvature.Registration.WaveHit
