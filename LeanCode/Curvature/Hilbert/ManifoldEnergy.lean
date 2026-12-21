import Curvature.Hilbert.ManifoldEnergy.Weak
import Curvature.Hilbert.SectionL2
import Curvature.Hilbert.Truncation

/-!
# Scalar energy space for a Riemannian three-manifold

Definition 6.8 (`st:hilbert-a:identification`) and Lemma 6.13
(`sc:hilbert:truncation`). Elements are actual L⁶ classes. The inverse
metric identifies the differential with a square-integrable tangent
section. Reading it in each chart gives the unique distributional
derivative of the chosen representative.
-/

open Filter MeasureTheory Set Manifold IsManifold Bundle
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Hilbert.ManifoldEnergy
open Harmonic (X volumeMeasure)
open Sobolev (HasWeakDeriv axis)

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
    {g : BilinearField I M} (hg : IsRiemannian I g) {S : ℝ}
local notation "T" => (fun x : M => TangentSpace I x)

/-- Sobolev's inequality for every compact smooth test. The differential
length is computed by raising with the actual inverse metric. -/
def SobolevBound (hg : IsRiemannian I g) (S : ℝ) : Prop :=
  0 ≤ S ∧ ∀ t : tests M, (eLpNorm t.val 6 (volumeMeasure hg)).toReal ≤
    S * (eLpNorm (fun x => Real.sqrt (g x (gradient I g t.val x) (gradient I g t.val x)))
      2 (volumeMeasure hg)).toReal

/-- All the results below hold in any chosen Borel orthonormal frame. -/
def frame (hg : IsRiemannian I g) : Ortho hg := Classical.choice (Sections.tangent_frame hg)

variable (U : Ortho hg)

theorem data (h : SobolevBound hg S) :
    EnergyData (volumeMeasure hg) (tests M) (differential hg U) S := by
  refine ⟨chain_tests hg U,h.1,fun t => ?_,fun _ _ _ => unique hg U⟩
  have he : (fun x => Real.sqrt (g x (gradient I g t.val x) (gradient I g t.val x))) =
      fun x => ‖differential hg U t x‖ := funext fun _ => (d_norm hg U t.val _).symm
  simpa only [he,eLpNorm_norm] using h.2 t

variable {hg U}

abbrev Space (h : SobolevBound hg S) := EnergySpace (data hg (frame hg) h)

variable {h : SobolevBound hg S}

/-- A geometric cotangent representative is recovered pointwise by
lowering the vector represented by the gradient coordinates. -/
def covector (u : Space h) (x : M) : TangentSpace I x →L[ℝ] ℝ :=
  evaluate hg (frame hg) x (u.differential x)

def raised (u : Space h) : ∀ x : M, TangentSpace I x :=
  letI : RiemannianBundle T := hg.tangentMetric
  (frame hg).fromCoords u.differential

theorem lower_raised (u : Space h) (x : M) : g x (raised u x) = covector u x := rfl

theorem raised_eq (u : Space h) (x : M) : raised u x = (g x).inverse (covector u x) := by
  rw [← lower_raised, (hg.invertible x).inverse_apply_self]

theorem raised_section (u : Space h) :
    letI : RiemannianBundle T := hg.tangentMetric
    Sections.MemL2 X (volumeMeasure hg) (raised u) := by
  letI : RiemannianBundle T := hg.tangentMetric
  exact (frame hg).mem_fromCoords (Lp.stronglyMeasurable _).measurable (Lp.memLp _)

theorem weak_differential (u : Space h) {f : M → ℝ}
    (hu : ⇑u.value =ᵐ[volumeMeasure hg] f)
    {χ : OpenPartialHomeomorph M X} (hχ : χ ∈ maximalAtlas I ∞ M) (i : Fin 3) :
    HasWeakDeriv volume ⟨χ.target,χ.open_target⟩ [axis i] (f ∘ χ.symm)
      (fun y => covector u (χ.symm y) (mfderiv I I χ.symm y (axis i))) :=
  weak hg (frame hg) (u.graph.congr hu EventuallyEq.rfl) hχ i

theorem weak_differential_unique (u : Space h) {f : M → ℝ}
    (hu : ⇑u.value =ᵐ[volumeMeasure hg] f) (b : ∀ x, TangentSpace I x →L[ℝ] ℝ)
    (hb : ∀ χ ∈ maximalAtlas I ∞ M, ∀ i : Fin 3,
      HasWeakDeriv volume ⟨χ.target,χ.open_target⟩ [axis i] (f ∘ χ.symm)
        (fun y => b (χ.symm y) (mfderiv I I χ.symm y (axis i)))) :
    ∀ᵐ x ∂volumeMeasure hg, b x = covector u x := by
  letI : RiemannianBundle T := hg.tangentMetric
  apply ae_of_charts hg
  intro χ hχ
  have he (i) := (hb χ hχ i).unique (weak_differential u hu hχ i)
  filter_upwards [ae_restrict_mem χ.open_target.measurableSet,ae_all_iff.mpr he] with y hy hy'
  let z := Sections.cotangentIso hg (frame hg) (χ.symm y) (b (χ.symm y))
  have hz : evaluate hg (frame hg) (χ.symm y) z = b (χ.symm y) := by
    change g _ _ = _
    rw [← Sections.cotangentIso_symm hg (frame hg) (χ.symm y) z]
    exact LinearIsometryEquiv.symm_apply_apply _ _
  rw [← hz,covector]
  apply congrArg (evaluate hg (frame hg) (χ.symm y))
  refine component_ext hg (frame hg) hχ hy (fun i => ?_)
  rw [component,hz]
  exact hy' i

theorem energy_pair (u v : Space h) :
    ⟪u,v⟫ = ∫ x, g x (raised u x) (raised v x) ∂volumeMeasure hg := by
  letI : RiemannianBundle T := hg.tangentMetric
  rw [(EnergySpace.inner_representatives u v EventuallyEq.rfl EventuallyEq.rfl).2.1]
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  have hi := ((frame hg).iso x).symm.inner_map_map (u.differential x) (v.differential x)
  exact hi.symm.trans (congrArg (fun k : BilinearField I M => k x (raised u x) (raised v x))
    hg.bundleMetric_inner)

theorem differential_norm (u : Space h) :
    (eLpNorm (fun x => Real.sqrt (g x (raised u x) (raised u x))) 2
      (volumeMeasure hg)).toReal = ‖u‖ := by
  letI : RiemannianBundle T := hg.tangentMetric
  rw [← EnergySpace.norm_differential u,Lp.norm_def]
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_norm_ae
  filter_upwards with x
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),← hg.tangent_norm]
  exact ((frame hg).iso x).symm.norm_map _

theorem identification (h : SobolevBound hg S) :
    CompleteSpace (Space h) ∧ DenseRange (EnergySpace.test (data hg (frame hg) h)) ∧
      ∀ u : Space h, ‖u.value‖ ≤ S * ‖u‖ ∧ ‖u.differential‖ = ‖u‖ :=
  ⟨inferInstance,EnergySpace.test_dense _,fun u => ⟨u.sobolev,u.norm_differential⟩⟩

/-- The selected representatives give the strict indicators, including
the zero derivative on the level sets. -/
theorem truncation (u : Space h) {f : M → ℝ} (hu : ⇑u.value =ᵐ[volumeMeasure hg] f)
    {c : ℝ} (hc : 0 ≤ c) :
    (∃ v : Space h, ⇑v.value =ᵐ[volumeMeasure hg] (fun x => min (f x) 0) ∧
      ∀ᵐ x ∂volumeMeasure hg, covector v x = if f x < 0 then covector u x else 0) ∧
    (∃ v : Space h, ⇑v.value =ᵐ[volumeMeasure hg] (fun x => max (f x - c) 0) ∧
      ∀ᵐ x ∂volumeMeasure hg, covector v x = if c < f x then covector u x else 0) := by
  obtain ⟨⟨v,hv,hd⟩,⟨w,hw,he⟩⟩ := u.truncation hu EventuallyEq.rfl hc
  have hz (x : M) : evaluate hg (frame hg) x 0 = 0 := by
    letI : RiemannianBundle T := hg.tangentMetric
    change g x (((frame hg).iso x).symm 0) = 0
    rw [map_zero,map_zero]
  refine ⟨⟨v,hv,?_⟩,⟨w,hw,?_⟩⟩
  · filter_upwards [hd] with x hx
    by_cases hlt : f x < 0 <;> simp [covector,hx,hlt,hz]
  · filter_upwards [he] with x hx
    by_cases hlt : c < f x <;> simp [covector,hx,hlt,hz]

end Curvature.Hilbert.ManifoldEnergy
