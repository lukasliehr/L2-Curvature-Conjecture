import Curvature.Optical.Buffer.Angular.OrdinaryFrame
import Curvature.Optical.FixedFace.Broad.FaceSizes
import Curvature.Optical.FixedFace.Ordinary.SectionRows

/-!
# The trace of the null second form on the closed slab

For `st:fd115-1:ordinary`. The trace τ of the phase is the trace of the signed chart. The traced
Riccati equation `Lτ = -|χ|² - dτ` holds on the interior and extends to the caps by continuity. The
metric rule gives `D_X^Pχ = D_X^Pχ̂ + (Xτ)γ/2`.
-/

open Finset Module Set
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Optical.FixedFace

open Angular (Sphere)
open AngularGeometry AngularGeometry.NormalSlab
open Bel (ChartPoint ChartSpace)
open Bel.Null (Index)
open Chart (Form)
open Projection

namespace Charts.Opposite

variable {S Λ η K : ℝ} {B : Lapse.Data S Λ η} {C : Charts B K} {P : SpherePhase B.product}
    {θ : Sphere} (hC : C.Opposite P θ) {p : ChartPoint}
include hC

/-- An orthonormal pair of the signed screen is one for the phase. -/
theorem pair_of (hp : p ∈ Lapse.slab S) {f : Fin 2 → ChartSpace}
    (hf : ScreenPair (B.g p) (V B C.U p) f) :
    P.ScreenPair p θ fun i => (0,f i) where
  mem i := by
    refine P.mem_plane.mpr ⟨?_,?_⟩
    · rw [PhaseSlab.T_pair B.product hp.1,mul_zero,neg_zero]
    · rw [hC.N hp]
      change B.metric p (0,_) (0,_) = 0
      rw [Lapse.Fields.metric_apply,mul_zero,zero_add]
      exact hf.normal i
  pair i j := by
    change B.metric p (0,_) (0,_) = _
    rw [Lapse.Fields.metric_apply,mul_zero,zero_add]
    exact hf.ortho i j

/-- The components of the null second form in a signed pair. -/
theorem chi_pair (hp : p ∈ Lapse.slab S) {f : Fin 2 → ChartSpace}
    (hf : ScreenPair (B.g p) (V B C.U p) f) (i j : Fin 2) :
    (P.jet p θ).chi (0,f i) (0,f j) = C.nullForm p (f i) (f j) := by
  have h (i : Fin 2) : C.screenPart p (0,f i) = f i := by
    have h₁ := (hC.pair_of hp hf).fix hp.1 (mem_univ θ) i
    rw [hC.proj hp] at h₁
    exact congrArg Prod.snd h₁
  rw [hC.chi hp,h,h]

theorem exists_signed_pair (hp : p ∈ Lapse.slab S) :
    ∃ f : Fin 2 → ChartSpace, ScreenPair (B.g p) (V B C.U p) f := by
  obtain ⟨b,hb⟩ := Buffer.exists_adapted (D := B.product) hp.1 P θ
  have h (i : Fin 2) : (0,(Bel.Null.axis b i).2) = Bel.Null.axis b i :=
    Prod.ext (Buffer.Adapted.fst_of (D := B.product) hp.1
      (P.mem_plane.mp (hb.pair.mem i)).1).symm rfl
  refine ⟨fun i => (Bel.Null.axis b i).2,fun i => ?_,fun i j => ?_⟩
  · have h₁ := (P.mem_plane.mp (hb.pair.mem i)).2
    rw [hC.N hp,← h i] at h₁
    change B.metric p (0,_) (0,_) = 0 at h₁
    rwa [Lapse.Fields.metric_apply,mul_zero,zero_add] at h₁
  · have h₁ := hb.pair.pair i j
    rw [← h i,← h j] at h₁
    change B.metric p (0,_) (0,_) = _ at h₁
    rwa [Lapse.Fields.metric_apply,mul_zero,zero_add] at h₁

/-- The trace of the phase is the trace of the signed chart. -/
theorem tau (hp : p ∈ Lapse.slab S) : PhaseSlab.tau P p θ = C.tau p := by
  obtain ⟨f,hf⟩ := hC.exists_signed_pair hp
  have hs : PhaseSlab.ScreenFrame P p θ fun i => (0,f i) :=
    ⟨fun a => PhaseSlab.mem_iff_proj P hp.1 (mem_univ θ) |>.mpr
      ((hC.pair_of hp hf).fix hp.1 (mem_univ θ) a),fun a c => (hC.pair_of hp hf).pair a c⟩
  rw [hs.tau hp.1 (mem_univ θ),Charts.tau,C.screenTrace_pair hp hf]
  exact sum_congr rfl fun i _ => hC.chi_pair hp hf i i

/-- `|χ|² = |χ̂|² + τ²/2` in a signed pair. -/
theorem chi_square (hp : p ∈ Lapse.slab S) {f : Fin 2 → ChartSpace}
    (hf : ScreenPair (B.g p) (V B C.U p) f) :
    P.size p θ (two (P.jet p θ).chi) ^ 2 =
      (∑ i, ∑ j, C.shearHat p (f i) (f j) ^ 2) + C.tau p ^ 2 / 2 := by
  have ht : C.tau p = ∑ i, C.nullForm p (f i) (f i) := C.screenTrace_pair hp hf _
  have hs (i j : Fin 2) : C.shearHat p (f i) (f j) =
      C.nullForm p (f i) (f j) - C.tau p / 2 * if i = j then 1 else 0 := by
    rw [← hf.ortho i j]
    rfl
  rw [(hC.pair_of hp hf).size_two hp.1 (mem_univ θ),Real.sq_sqrt (sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [hC.chi_pair hp hf,hs]
  rw [Fin.sum_univ_two] at ht
  simp only [Fin.sum_univ_two,Fin.isValue,zero_ne_one,one_ne_zero,if_true,if_false]
  rw [ht]
  ring

/-- **The traced Riccati equation** `Lτ = -|χ|² - dτ` on the closed slab. -/
theorem outgoing_tau (hp : p ∈ Lapse.slab S) :
    diff B.times (fun q => PhaseSlab.tau P q θ) p (P.L p θ) =
      -P.size p θ (two (P.jet p θ).chi) ^ 2 - (P.jet p θ).d * PhaseSlab.tau P p θ := by
  have hd : diff B.times (fun q => PhaseSlab.tau P q θ) p =
      fderivWithin ℝ C.tau (Lapse.slab S) p :=
    fderivWithin_congr (fun q hq => hC.tau hq) (hC.tau hp)
  rw [hd,hC.tau hp,hC.d hp,hC.L hp]
  have hχ := screen_tensor (chi_field P) (mem_univ θ)
  have h₁ : ContinuousOn (fun q => fderivWithin ℝ C.tau (Lapse.slab S) q (FixedFace.L B C.U q))
      (Lapse.slab S) := (along_smooth B.toFramed C.tau_smooth C.L_contDiff).continuousOn
  have h₂ : ContinuousOn (fun q => -P.size q θ (two (P.jet q θ).chi) ^ 2 -
      C.deltaMinus q * C.tau q) (Lapse.slab S) :=
    (((PhaseFields.screen_continuousOn hχ).pow 2).neg).sub
      (C.deltaMinus_smooth.continuousOn.mul C.tau_smooth.continuousOn)
  have hS : 0 < S := B.time.1
  have hc : p ∈ closure (Ioo 0 S ×ˢ (univ : Set ChartSpace)) := by
    rw [closure_prod_eq,closure_Ioo hS.ne,closure_univ]
    exact hp
  have hi : Ioo 0 S ×ˢ (univ : Set ChartSpace) ⊆ Lapse.slab S :=
    prod_mono Ioo_subset_Icc_self Subset.rfl
  refine sub_eq_zero.mp (((h₁.sub h₂) p hp).mono hi |>.eq_const_of_mem_closure hc fun q hq => ?_)
  have ht : q.1 ∈ interior (Icc 0 S) := by rw [interior_Icc]; exact hq.1
  let q' : Interior B := (⟨q.1,ht⟩,q.2)
  have hq' : slabPoint q' = q := rfl
  obtain ⟨f,hf⟩ := C.exists_pair q'
  have h := C.row_trace q' hf
  rw [hq'] at h hf
  change fderivWithin ℝ C.tau (Lapse.slab S) q (FixedFace.L B C.U q) - (-_ - _) = 0
  rw [h,hC.chi_square (hi hq) hf]
  ring

end Charts.Opposite

end Curvature.Optical.FixedFace
