import Curvature.Optical.InitialCap.Slab.AngularTraces
import Curvature.Strategy.Provisional.CapTraces

/-!
# Angular bounds for the prepared physical seed

Lemma `st:fd152-1:cap-angular`. The two phases of a cap input are `P_σ(x,ω) = -U(x,-σω)`. Their
lapses and normals are those of the seed at the angle `-σω`, so the defect lemma of the physical cap
bounds `log b`, its angular differential and the Gram form of `d_ωN`. At size zero all three terms
vanish. The differential of `ω ↦ -σω` is an isometry of the tangent planes.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped Curvature.Optical.Slab ContDiff Topology Manifold RealInnerProductSpace
open scoped Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere planeAt)
open Dispersive (angularD)
open Dispersive.Rays (TransportedDatum)
open Initial
open Initial.Annulus (CutoffInput Parameters)
open Initial.CapArea (frame)
open Initial.Inversion (Seed)
open Optical
open Optical.InitialCap (Slice slice seedSlice)
open Optical.NormalData (Sign plus minus signs)
open RicciCoordinates (Mat form field)

set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 550000

/-! ### Phases on a slice -/

section Phase
variable (g : Space → Mat 3) (u : Seed) (σ : Sign) (θ : Sphere) (x : Space)

/-- The lapse `b = |d_xu|_g^{-1}` of a phase on a slice with the metric `g`. -/
def seedLapse : ℝ :=
  (√(form (g x) ((field g x).inverse (Dx u θ x)) ((field g x).inverse (Dx u θ x))))⁻¹

/-- The unit normal `N = b grad_g u`. -/
def seedNormal : Space := seedLapse g u θ x • (field g x).inverse (Dx u θ x)

/-- The bilinear form `(d_ωN)^*g(d_ωN) - g_{S²}` at a fixed point of the slice. -/
def seedGram : planeAt θ →L[ℝ] planeAt θ →L[ℝ] ℝ :=
  (form (g x)).bilinearComp (angularD (fun ν => seedNormal g u ν x) θ)
    (angularD (fun ν => seedNormal g u ν x) θ) - innerSL ℝ

/-- The phase `P_σ(x,ω) = -U(x,-σω)` of a cap with the seed `U`. -/
def capPhase : Seed := fun q => -u (q.1,seedArgument σ q.2)

theorem capPhase_minus : capPhase u minus (x,θ) = -u (x,θ) := by
  rw [capPhase,seedArgument_minus]

theorem capPhase_plus : capPhase u plus (x,θ) = -u (x,-θ) := by
  rw [capPhase,seedArgument_plus]

theorem capPhase_Dx : Dx (capPhase u σ) θ x = -Dx u (seedArgument σ θ) x := fderiv_fun_neg

/-- The sum of the three angular defects of a phase is at most `M` everywhere on the slice. -/
structure AngularCap (M : ℝ) : Prop where
  nonzero : ∀ θ x, Dx u θ x ≠ 0
  bound : ∀ θ x, |Real.log (seedLapse g u θ x)| +
    ‖angularD (fun ν => Real.log (seedLapse g u ν x)) θ‖ + ‖seedGram g u θ x‖ ≤ M

end Phase

/-! ### The phases of a slice -/

section Slice
variable (C : Slice) (σ : Sign) (θ : Sphere) (x : Space)

theorem seedLapse_slice : seedLapse C.g (capPhase C.u σ) θ x = C.b (seedArgument σ θ) x := by
  rw [seedLapse,capPhase_Dx,map_neg,map_neg (form (C.g x)),_root_.neg_apply,map_neg,neg_neg]
  rfl

theorem seedNormal_slice : seedNormal C.g (capPhase C.u σ) θ x = C.N (seedArgument σ θ) x := by
  rw [seedNormal,seedLapse_slice,capPhase_Dx,map_neg,smul_neg]
  rfl

theorem seedArgument_smooth : ContMDiff (𝓡 2) (𝓡 2) ∞ (seedArgument σ) := by
  rcases signs σ with rfl | rfl
  · rw [show seedArgument plus = Neg.neg from funext seedArgument_plus]
    exact contMDiff_neg_sphere
  · rw [show seedArgument minus = id from funext seedArgument_minus]
    exact contMDiff_id

theorem turnAngle_inner (e f : planeAt θ) : ⟪turnAngle σ θ e,turnAngle σ θ f⟫ = ⟪e,f⟫ := by
  change ⟪-(σ.val • e.val),-(σ.val • f.val)⟫ = ⟪e.val,f.val⟫
  rw [inner_neg_neg,real_inner_smul_left,real_inner_smul_right,← mul_assoc,
    TransportedDatum.sign_sq,one_mul]

/-- The pointwise bounds of a slice give the bounds of both phases `P_σ`. -/
theorem slice_angular (hr : ∀ x w, Dx C.u w x ≠ 0) {M : ℝ}
    (h : ∀ w x, |Real.log (C.b w x)| + C.logLength w x + C.gramLength w x ≤ M) :
    AngularCap C.g (capPhase C.u σ) M := by
  have r := C.regular hr
  obtain ⟨hb,hN⟩ := InitialCap.bridge_smooth C r
  refine ⟨fun θ x => ?_,fun θ x => ?_⟩
  · rw [capPhase_Dx]
    exact neg_ne_zero.mpr (hr x _)
  have hs : ContMDiff (𝓡 2) (𝓘(ℝ,Space).prod (𝓡 2)) ∞ fun ν => (x,seedArgument σ ν) :=
    contMDiff_const.prodMk (seedArgument_smooth σ)
  have hl : ContMDiffAt (𝓡 2) 𝓘(ℝ,ℝ) ∞ (fun ν => Real.log (C.b (seedArgument σ ν) x)) θ :=
    (Real.contDiffAt_log.mpr (InitialCap.b_pos C r _ x).ne').contMDiffAt.comp θ
      ((hb.comp hs).contMDiffAt)
  have hn : ContMDiffAt (𝓡 2) 𝓘(ℝ,Space) ∞ (fun ν => C.N (seedArgument σ ν) x) θ :=
    (hN.comp hs).contMDiffAt
  have h₁ : (fun ν => Real.log (seedLapse C.g (capPhase C.u σ) ν x)) =
      fun ν => Real.log (C.b (seedArgument σ ν) x) :=
    funext fun ν => congrArg Real.log (seedLapse_slice C σ ν x)
  have h₂ : (fun ν => seedNormal C.g (capPhase C.u σ) ν x) = fun ν => C.N (seedArgument σ ν) x :=
    funext fun ν => seedNormal_slice C σ ν x
  refine le_trans (add_le_add (add_le_add (le_of_eq ?_) ?_) ?_) (h (seedArgument σ θ) x)
  · rw [seedLapse_slice]
  · rw [h₁]
    refine (angularD_turned (fun q => Real.log (C.b q x)) σ θ hl).trans_eq ?_
    simp only [Real.norm_eq_abs,sq_abs]
    rfl
  · let W : planeAt (seedArgument σ θ) →L[ℝ] Space :=
      (fderiv ℝ ((fun q => C.N q x) ∘ Coercivity.radial) (seedArgument σ θ).val).comp
        (planeAt (seedArgument σ θ)).subtypeL
    let F : planeAt (seedArgument σ θ) →L[ℝ] planeAt (seedArgument σ θ) →L[ℝ] ℝ :=
      (form (C.g x)).bilinearComp W W - innerSL ℝ
    have hF : ‖F‖ ≤ C.gramLength (seedArgument σ θ) x := by
      refine (opNorm_frame₂ (frame (seedArgument σ θ)) F).trans_eq ?_
      simp only [Real.norm_eq_abs,sq_abs]
      rfl
    refine le_trans ?_ hF
    refine ContinuousLinearMap.opNorm_le_bound₂ _ (ContinuousLinearMap.opNorm_nonneg F)
      fun e f => ?_
    have he : seedGram C.g (capPhase C.u σ) θ x e f = F (turnAngle σ θ e) (turnAngle σ θ f) := by
      change form (C.g x) (angularD (fun ν => seedNormal C.g (capPhase C.u σ) ν x) θ e)
          (angularD (fun ν => seedNormal C.g (capPhase C.u σ) ν x) θ f) - ⟪e,f⟫ =
        form (C.g x) (W (turnAngle σ θ e)) (W (turnAngle σ θ f)) -
          ⟪turnAngle σ θ e,turnAngle σ θ f⟫
      rw [h₂,PhaseSlab.angularD_radial hn,PhaseSlab.angularD_radial hn,
        d_turned (fun q => C.N q x),d_turned (fun q => C.N q x),turnAngle_inner]
      rfl
    rw [he,← turnAngle_norm σ θ e,← turnAngle_norm σ θ f]
    exact F.le_opNorm₂ _ _

/-- All terms vanish at size zero. -/
theorem affine_angular {C : Slice} (h : C.Affine) (w : Sphere) (x : Space) :
    |Real.log (C.b w x)| + C.logLength w x + C.gramLength w x = 0 := by
  have hb (z : Sphere) (y : Space) : Real.log (C.b z y) = 0 := by
    rw [(h.lapses z y).1,Real.log_one]
  have h₁ : C.logLength w x = 0 := by
    refine (congrArg Real.sqrt (Finset.sum_eq_zero fun i _ => ?_)).trans Real.sqrt_zero
    have hz : InitialCap.delta (fun z y => Real.log (C.b z y)) w x (frame w i) = 0 := by
      have hf : (fun z y => Real.log (C.b z y)) = fun _ _ => (0:ℝ) :=
        funext fun z => funext fun y => hb z y
      rw [hf]
      change fderiv ℝ (fun _ : Space => (0:ℝ)) w.val (frame w i).val = 0
      rw [fderiv_const_apply,_root_.zero_apply]
    rw [hz,sq,zero_mul]
  have h₂ : C.gramLength w x = 0 := by
    refine (congrArg Real.sqrt (Finset.sum_eq_zero fun i _ =>
      Finset.sum_eq_zero fun j _ => ?_)).trans Real.sqrt_zero
    exact (congrArg (· ^ 2) (h.defects w x (frame w i) (frame w j)).2.2.1).trans (by norm_num)
  rw [hb,h₁,h₂,abs_zero,add_zero,add_zero]

end Slice

/-! ### The lemma -/

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- **Lemma** `st:fd152-1:cap-angular`. For a common cap preparation there are `ε_A ∈ (0,ε_g]` and
`C_A'` such that for every cap input of size `ε_in ≤ ε_A`, including zero, both phases
`P_σ(x,ω) = -U(x,-σω)` have nonzero spatial differentials and satisfy
`|log b_σ| + |d_ω log b_σ| + ‖(d_ωN_σ)^*g₀(d_ωN_σ) - g_{S²}‖ ≤ C_A'ε_in` in the metric `g₀` of the
input. -/
theorem cap_angular (P : Preparation p) : ∃ εA CA : ℝ, εA ∈ Ioc 0 P.threshold ∧ 0 < CA ∧
    ∀ (D : CutoffInput p) (hs : D.d.η.toReal ≤ P.threshold), D.d.η.toReal ≤ εA → ∀ σ : Sign,
      AngularCap D.h (capPhase (P.U D hs) σ) (CA * D.d.η.toReal) := by
  obtain ⟨ηg,Cc,Cr,hη,hC,hr,H⟩ := InitialCap.cap_defects P.seed
  refine ⟨ηg,Cc,⟨hη.1,hη.2.trans (min_le_right _ _)⟩,hC,fun D hs hd σ => ?_⟩
  rcases (ENNReal.toReal_nonneg : 0 ≤ D.d.η.toReal).eq_or_lt with hz | hz
  · have ha := InitialCap.slice_affine P.seed D hs P.basis hz.symm (n := fun _ => 1)
      contDiff_const fun _ => one_pos
    rw [← hz,mul_zero]
    exact slice_angular (seedSlice P.seed D hs P.basis) σ (fun x w => (ha.covector w x).2)
      fun w x => (affine_angular ha w x).le
  · have h := H D hs P.basis (n := fun _ => 1) contDiff_const (fun _ => one_pos) hz hd
    refine slice_angular (seedSlice P.seed D hs P.basis) σ h.regular fun w x => ?_
    have hp := h.pointwise w x (frame w 0) (frame w 0) (frame w 0) ((frame w).orthonormal.1 0)
      ((frame w).orthonormal.1 0) ((frame w).orthonormal.1 0)
    refine le_trans ?_ hp
    have h₁ := norm_nonneg ((seedSlice P.seed D hs P.basis).N w x + w.val)
    have h₂ := norm_nonneg ((seedSlice P.seed D hs P.basis).W w x (frame w 0) + (frame w 0).val)
    have h₃ := norm_nonneg ((seedSlice P.seed D hs P.basis).normalHessian w x (frame w 0)
      (frame w 0) - ⟪frame w 0,frame w 0⟫ • w.val)
    have h₄ : 0 ≤ (seedSlice P.seed D hs P.basis).angularLength w x := Real.sqrt_nonneg _
    change _ ≤ ‖(seedSlice P.seed D hs P.basis).N w x + w.val‖ +
      ‖(seedSlice P.seed D hs P.basis).W w x (frame w 0) + (frame w 0).val‖ +
      ‖(seedSlice P.seed D hs P.basis).normalHessian w x (frame w 0) (frame w 0) -
        ⟪frame w 0,frame w 0⟫ • w.val‖ +
      |Real.log ((seedSlice P.seed D hs P.basis).b w x)| +
      (seedSlice P.seed D hs P.basis).logLength w x +
      (seedSlice P.seed D hs P.basis).angularLength w x +
      (seedSlice P.seed D hs P.basis).gramLength w x
    linarith

/-! ### The signed phases of a transported datum -/

section Transported
variable {S : ℝ} (T : TransportedDatum S) (σ : Sign) (θ : Sphere) (x : Space)

theorem seedLapse_transported :
    seedLapse (capArrays T σ).g (capSeed T σ) θ x = T.b σ (0,x) θ := by
  rw [← _root_.inv_inj,T.b_inv (p := (0,x)) (zero_time T),seedLapse,inv_inv]
  change √(field (capArrays T σ).g x _ _) = √(T.slab.slice (0,x) _ _)
  rw [capArrays_metric]
  rfl

theorem seedNormal_transported :
    seedNormal (capArrays T σ).g (capSeed T σ) θ x = T.V σ (0,x) θ := by
  rw [seedNormal,seedLapse_transported,capArrays_metric]
  rfl

/-- The three angular defects of the signed phase at time zero. -/
theorem transported_angular {M : ℝ} (h : AngularCap (capArrays T σ).g (capSeed T σ) M) :
    |Real.log (T.b σ (0,x) θ)| + ‖angularD (fun ν => Real.log (T.b σ (0,x) ν)) θ‖ +
      ‖(T.slab.slice (0,x)).bilinearComp (angularD (fun ν => T.V σ (0,x) ν) θ)
        (angularD (fun ν => T.V σ (0,x) ν) θ) - innerSL ℝ‖ ≤ M := by
  have hb := h.bound θ x
  rw [seedGram,show form ((capArrays T σ).g x) = T.slab.slice (0,x) from capArrays_metric T σ x]
    at hb
  simp only [seedLapse_transported,seedNormal_transported] at hb
  exact hb

end Transported

/-- The angular bounds for the signed phases of a transported datum that starts from a cap input. -/
theorem transported_cap_angular (P : Preparation p) : ∃ εA CA : ℝ, εA ∈ Ioc 0 P.threshold ∧
    0 < CA ∧ ∀ (D : CutoffInput p) (hs : D.d.η.toReal ≤ P.threshold), D.d.η.toReal ≤ εA →
      (∀ σ, AngularCap D.h (capPhase (P.U D hs) σ) (CA * D.d.η.toReal)) ∧
      ∀ {S : ℝ} (T : TransportedDatum S), CapValues P D hs T → ∀ (σ : Sign) (θ : Sphere)
        (x : Space), |Real.log (T.b σ (0,x) θ)| +
          ‖angularD (fun ν => Real.log (T.b σ (0,x) ν)) θ‖ +
          ‖(T.slab.slice (0,x)).bilinearComp (angularD (fun ν => T.V σ (0,x) ν) θ)
            (angularD (fun ν => T.V σ (0,x) ν) θ) - innerSL ℝ‖ ≤ CA * D.d.η.toReal := by
  obtain ⟨εA,CA,hε,hC,H⟩ := cap_angular P
  refine ⟨εA,CA,hε,hC,fun D hs hd => ⟨H D hs hd,fun {S} T hT σ θ x => ?_⟩⟩
  refine transported_angular T σ θ x ?_
  have hu : capSeed T σ = capPhase (P.U D hs) σ := funext fun q => hT.v σ q.1 q.2
  rw [hu,(hT.matrices σ).1]
  exact H D hs hd σ

end Curvature.Strategy.Provisional
