import Curvature.Initial.RowRadial.Mass

/-!
# One exceptional set for both inputs and every restriction

The integrable radial function at a good angle restricts to
the pullback of any Borel spectral subset. No exceptional set
depends on this subset, the phase coordinate or the spatial
point. On the common null set use zero for both profiles and
both b-functions.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.RowRadial
open Angular (Sphere Space σ)
open DiagonalCaps (Geometry Caps Side)
open StructuredSymbol (Pair)
open Inversion (Seed)
open CompactPair (Coefficient Admissible wave frequencies)
open Coarea.Polar (radial)
open Differentiate (unit normalization)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false


open RadialPlancherel (φ energy mass)
open Atoms.FourierScale (kernel)

variable {A : Caps} (D : Side A) (f : D.inputs)

def sectionValue (w : Sphere) (r : ℝ) := (r : ℂ) * D.rep f (r • w.val)

theorem section_ae (w : Sphere) :
    sectionValue D f w =ᵐ[radial] φ multiplier (D.rep f) w :=
  (ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))).mono
    fun _ hr => (slice_eq D f w hr).symm

theorem section_mass :
    (∫⁻ w, ∫⁻ r, ‖sectionValue D f w r‖ₑ ∂radial ∂σ) = eLpNorm (quotient D f) 1 volume := by
  rw [← input_eq,eLpNorm_one_eq_lintegral_enorm,← (data D f).mass_total]
  exact lintegral_congr fun w => lintegral_congr_ae
    ((section_ae D f w).mono fun _ he => congrArg (‖·‖ₑ) he)

theorem section_energy :
    (∫⁻ w, ∫⁻ r, ‖sectionValue D f w r‖ₑ^2 ∂radial ∂σ) = ‖f.val‖ₑ^2 := by
  rw [← b_energy]
  refine lintegral_congr_ae ((good D f).mono fun w hw => ?_)
  dsimp only
  rw [← ofReal_norm,Real.norm_of_nonneg (b_nonneg D f w),b_sq D f hw]
  exact lintegral_congr_ae ((section_ae D f w).mono fun r hr =>
    congrArg (fun z : ℂ => ‖z‖ₑ ^ 2) hr)

def Restricted (w : Sphere) : Prop :=
  ∀ E : Set Space, MeasurableSet E →
    let F := fun r : ℝ => (r : ℂ) * E.indicator (D.rep f) (r • w.val)
    Integrable F radial ∧ MemLp F 2 radial ∧
      ∀ s, Integrable (fun r => kernel r s * F r) radial

theorem restrictions {w : Sphere} (hw : w ∉ exceptional D f) : Restricted D f w := by
  intro E he
  let Z := (fun r : ℝ => r • w.val) ⁻¹' E
  have hm : MeasurableSet Z := (measurable_id.smul measurable_const) he
  have hh : (fun r : ℝ => (r:ℂ) * E.indicator (D.rep f) (r • w.val)) =
      Z.indicator (sectionValue D f w) := by
    funext r
    by_cases h : r • w.val ∈ E
    · rw [indicator_of_mem h,indicator_of_mem (show r ∈ Z from h)]
      rfl
    rw [indicator_of_notMem h,indicator_of_notMem (show r ∉ Z from h),mul_zero]
  dsimp only
  rw [hh]
  obtain ⟨hi,hp⟩ := (data D f).slice hw
  have hi' := (hi.congr (section_ae D f w).symm).indicator hm
  exact ⟨hi',(hp.ae_eq (section_ae D f w).symm).indicator hm,
    RadialPlancherel.line_integrable (by rw [hh]; exact hi')⟩

def masked (Z : Set Sphere) (w : Sphere) (s : ℝ) :=
  Zᶜ.indicator (fun z => profile D f z s) w

def maskedB (Z : Set Sphere) := Zᶜ.indicator (b D f)

variable {Z : Set Sphere}

theorem masked_measurable (hz : MeasurableSet Z) :
    Measurable (fun z : ℝ × Sphere => masked D f Z z.2 z.1) := by
  have he : (fun z : ℝ × Sphere => masked D f Z z.2 z.1) =
      (Prod.snd ⁻¹' Zᶜ).indicator (fun z : ℝ × Sphere => profile D f z.2 z.1) := by
    funext z
    by_cases h : z.2 ∈ Z <;> simp [masked,h]
  rw [he]
  exact (profile_measurable D f).indicator (measurable_snd hz.compl)

theorem masked_agrees (hz : σ Z = 0) :
    ∀ᵐ w ∂σ, masked D f Z w = profile D f w ∧ maskedB D f Z w = b D f w := by
  filter_upwards [ae_iff.mpr (show σ {w | ¬ w ∉ Z} = 0 by simpa using hz)] with w hw
  exact ⟨funext fun s => indicator_of_mem (mem_compl hw) _,indicator_of_mem (mem_compl hw) _⟩

theorem masked_norm (Z : Set Sphere) (w : Sphere) :
    eLpNorm (masked D f Z w) 2 volume = ENNReal.ofReal (√(2*π)*maskedB D f Z w) := by
  by_cases hw : w ∈ Z
  · have hh : masked D f Z w = 0 := funext fun _ => indicator_of_notMem (notMem_compl_iff.mpr hw) _
    simp [hh,maskedB,hw]
  have hh : masked D f Z w = profile D f w := funext fun _ => indicator_of_mem (mem_compl hw) _
  rw [hh,maskedB,indicator_of_mem (mem_compl hw),profile_norm]

theorem common {B : Caps} (E : Side B) (g : E.inputs) :
    ∃ Z : Set Sphere, MeasurableSet Z ∧ σ Z = 0 ∧
      ∀ w ∉ Z, Restricted D f w ∧ Restricted E g w ∧
        (∀ s, masked D f Z w s = ∫ r, kernel r s * sectionValue D f w r ∂radial) ∧
        (∀ s, masked E g Z w s = ∫ r, kernel r s * sectionValue E g w r ∂radial) := by
  obtain ⟨hl,hl'⟩ := exceptional_null D f
  obtain ⟨hr,hr'⟩ := exceptional_null E g
  refine ⟨exceptional D f ∪ exceptional E g,hl.union hr,measure_union_null hl' hr',fun w hw => ?_⟩
  have ha := not_or.mp hw
  refine ⟨restrictions D f ha.1,restrictions E g ha.2,fun s => ?_,fun s => ?_⟩
  · rw [masked,indicator_of_mem (mem_compl hw)]
    exact profile_apply D f ha.1 s
  rw [masked,indicator_of_mem (mem_compl hw)]
  exact profile_apply E g ha.2 s

end Curvature.Initial.RowRadial
