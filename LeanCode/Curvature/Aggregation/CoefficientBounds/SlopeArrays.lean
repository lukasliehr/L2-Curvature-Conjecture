import Curvature.Aggregation.AngularSlots.SingleSlots
import Curvature.Aggregation.CoefficientBounds.CompactSizes
import Curvature.Aggregation.GeometricRows.Rows
import Curvature.Aggregation.PrefixData.Coefficients

/-!
# The arrays of the differentiated coefficients

For Lemma `st:fd144-1:tensor-rows`. The fields of the five rows are `Nτ` and `d_Pτ` at the unprimed
angle and `∇_Pχ`, `∇_PΞ`, `d_P(k(N,N))` at the primed one, with the screen form
`Ξ = ζ - (d_P log b)/2`. The derivatives of `χ` and `Ξ` are the intrinsic ones of the sections. On
screen vectors they agree with the slice derivatives of the zero extensions in the rows, because the
derivative of the projected extension enters both. Their own `L²` norms are at most `C η`, if this
holds for `∇_P(d_P log b)`.
-/

open Filter Set MeasureTheory Metric Module
open scoped ContDiff ENNReal NNReal Topology
noncomputable section

namespace Curvature.Aggregation.CapInputs

open Angular (Space Sphere)
open Dispersive.Rays (scalar joint_eval joint_const joint_diff joint_N joint_gradP)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.MassiveShear (chi_screen kappa_screen screen_tensor zeta_screen)
open Optical.NormalData (Event)
open Optical.PhaseSlab (SmoothSlots projN)
open PrefixData (logSlope logSlope_eq slopeScreen)
open TransportCap (SliceFrame)

/-- The differentiated coefficients of the rows: `Nτ, d_Pτ, ∇_Pχ, ∇_PΞ, d_P(k(N,N))`. -/
inductive SlopeArray
  | Ntau | dPtau | nablaChi | nablaXi | dPk

/-- The number of slots, with the derivative in front. -/
def SlopeArray.rank : SlopeArray → ℕ
  | Ntau => 0
  | dPtau => 1
  | nablaChi => 3
  | nablaXi => 2
  | dPk => 1

variable {S Kg : ℝ}

namespace ChartedSlab

variable (G : ChartedSlab S Kg)

/-- The screen form `Ξ = ζ - (d_P log b)/2` on the slab. -/
def torsionForm (q : Event) (θ : Sphere) : Event [×1]→L[ℝ] ℝ :=
  one (G.phase.jet q θ).zeta - (1/2:ℝ) • logSlope G.phase θ q

theorem logSlope_screen : G.phase.ScreenField fun q θ => logSlope G.phase θ q :=
  (congrArg G.phase.ScreenField (funext fun q => funext fun θ =>
    congrFun (logSlope_eq G.phase θ) q)).mpr
      (MassiveShear.ScreenField.sub (zeta_screen G.phase) (kappa_screen G.phase))

theorem torsionForm_screen : G.phase.ScreenField G.torsionForm :=
  MassiveShear.ScreenField.sub (zeta_screen G.phase)
    (MassiveShear.ScreenField.const_smul G.logSlope_screen (1/2))

/-- The differentiated coefficients as covariant spatial tensors, with zero extension of the screen
tensors. -/
def slopeTensor : (Z : SlopeArray) → Event → Sphere → Space [×Z.rank]→L[ℝ] ℝ
  | .Ntau, q, θ => scalar Space (G.normalD θ (fun q => PhaseSlab.tau G.phase q θ) q)
  | .dPtau, q, θ => one (Canonical.screenD G.phase q θ fun q => PhaseSlab.tau G.phase q θ)
  | .nablaChi, q, θ =>
      Canonical.spatialSlots (G.phase.nabla θ (fun q => two (G.phase.jet q θ).chi) q)
  | .nablaXi, q, θ => Canonical.spatialSlots (G.phase.nabla θ (fun q => G.torsionForm q θ) q)
  | .dPk, q, θ => one (Canonical.screenD G.phase q θ fun q => Canonical.K G.phase q θ)

theorem slopeTensor_chi (q : Event) (θ : Sphere) (v : Fin (SlopeArray.rank .nablaChi) → Space) :
    G.slopeTensor .nablaChi q θ v =
      Canonical.spatialSlots (G.phase.nabla θ (fun q => two (G.phase.jet q θ).chi) q) v :=
  congrArg (fun T : Space [×3]→L[ℝ] ℝ => T v) (rfl : G.slopeTensor .nablaChi q θ = _)

theorem slopeTensor_Xi (q : Event) (θ : Sphere) (v : Fin (SlopeArray.rank .nablaXi) → Space) :
    G.slopeTensor .nablaXi q θ v =
      Canonical.spatialSlots (G.phase.nabla θ (fun q => G.torsionForm q θ) q) v :=
  congrArg (fun T : Space [×2]→L[ℝ] ℝ => T v) (rfl : G.slopeTensor .nablaXi q θ = _)

/-- The metric length of a differentiated coefficient. -/
def slopeSize (Z : SlopeArray) (q : Event) (θ : Sphere) : ℝ :=
  Canonical.len G.slab q (G.slopeTensor Z q θ)

/-! ### Regularity -/

theorem joint_normalK : G.phase.JointFunction fun q θ => Canonical.K G.phase q θ :=
  .of fun _ hψ => ⟨_,fun _ hθ => PositivePhase.comp_delta hψ hθ⟩

/-- The values on constant vectors are jointly smooth on the slab. -/
theorem slopeTensor_joint (Z : SlopeArray) (v : Fin Z.rank → Space) :
    ∃ f : Event → Sphere → ℝ, G.phase.JointFunction f ∧
      ∀ q : Event, q.1 ∈ Icc 0 S → ∀ θ, G.slopeTensor Z q θ v = f q θ := by
  have hd {f : Event → Sphere → ℝ} (hf : G.phase.JointFunction f) (w : Space) :
      ∃ g : Event → Sphere → ℝ, G.phase.JointFunction g ∧ ∀ q : Event, q.1 ∈ Icc 0 S → ∀ θ,
        Canonical.screenD G.phase q θ (fun q => f q θ) w = g q θ := by
    refine ⟨_,joint_eval (joint_gradP hf) fun _ : Fin 1 => joint_const w,fun q hq θ => ?_⟩
    change _ = diff (E := Space) (Time.Domain.closedInterval G.pos) (fun q => f q θ) q
      (G.phase.proj q θ (0,w))
    rw [PhaseSlab.proj_slice]
    rfl
  have hn {r : ℕ} {F : Event → Sphere → Event [×r]→L[ℝ] ℝ} (hF : G.phase.ScreenField F)
      (w : Fin (r+1) → Space) : ∃ g : Event → Sphere → ℝ, G.phase.JointFunction g ∧
        ∀ q : Event, q.1 ∈ Icc 0 S → ∀ θ,
          Canonical.spatialSlots (G.phase.nabla θ (fun q => F q θ) q) w = g q θ :=
    ⟨_,joint_eval hF.nabla.smooth fun i => joint_const (w i),fun _ _ _ => rfl⟩
  cases Z with
  | Ntau => exact ⟨_,joint_diff (TransportCap.joint_tau G.phase) joint_N,fun q _ θ => rfl⟩
  | dPtau => exact hd (TransportCap.joint_tau G.phase) (v (0 : Fin 1))
  | nablaChi =>
    obtain ⟨g,hg,h⟩ := hn (chi_screen G.phase) v
    exact ⟨g,hg,fun q hq θ => (G.slopeTensor_chi q θ v).trans (h q hq θ)⟩
  | nablaXi =>
    obtain ⟨g,hg,h⟩ := hn G.torsionForm_screen v
    exact ⟨g,hg,fun q hq θ => (G.slopeTensor_Xi q θ v).trans (h q hq θ)⟩
  | dPk => exact hd G.joint_normalK (v (0 : Fin 1))

theorem slopeTensor_continuous (Z : SlopeArray) (v : Fin Z.rank → Space) :
    ContinuousOn (fun z : Event × Sphere => G.slopeTensor Z z.1 z.2 v)
      ((Icc 0 S ×ˢ univ) ×ˢ univ) := by
  obtain ⟨f,hf,h⟩ := G.slopeTensor_joint Z v
  exact (PhaseSlab.joint_continuousOn hf).congr fun z hz => h z.1 hz.1.1 z.2

/-- The components of a differentiated coefficient in a frame of the slices. -/
def slopeArray (e : SliceFrame G.slab) (Z : SlopeArray) (q : Event) (θ : Sphere) : Slots Z.rank :=
  WithLp.toLp 2 fun I => (G.slopeTensor Z q θ fun i => e.basis q (I i) : ℂ)

theorem slopeArray_borel (e : SliceFrame G.slab) (Z : SlopeArray) :
    JointBorel S (G.slopeArray e Z) :=
  G.components_borel e (T := fun q θ =>
    (G.slopeTensor Z q θ).compContinuousLinearMap fun _ => .snd ℝ ℝ Space) fun v => by
      obtain ⟨f,hf,h⟩ := G.slopeTensor_joint Z v
      exact JointBorel.congr (TransportCap.joint_borel hf) fun q hq θ => h q hq θ

/-! ### Lengths -/

section Slab

variable {q : Event} (hq : q.1 ∈ Icc 0 S)
include hq

theorem slopeArray_norm (e : SliceFrame G.slab) (Z : SlopeArray) (θ : Sphere) :
    ‖G.slopeArray e Z q θ‖ = G.slopeSize Z q θ := by
  rw [slopeSize,Canonical.len_frame (D := G.slab) hq (e.ortho q hq),EuclideanSpace.norm_eq]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun I _ => ?_)
  exact congrArg (· ^ 2) (Complex.norm_real _)

theorem nabla_length {r : ℕ} {F : Event → Sphere → Event [×r]→L[ℝ] ℝ}
    (hF : G.phase.ScreenField F) (θ : Sphere) :
    Canonical.len G.slab q (Canonical.spatialSlots (G.phase.nabla θ (fun q => F q θ) q)) =
      G.phase.size q θ (G.phase.nabla θ (fun q => F q θ) q) :=
  (G.size_pull hq θ (hF.nabla.screen q hq θ (mem_univ θ))).symm

/-- `∇_PΞ = ∇_Pζ - ∇_P(d_P log b)/2`. -/
theorem nabla_torsionForm (θ : Sphere) : G.phase.nabla θ (fun q => G.torsionForm q θ) q =
    G.phase.nabla θ (fun q => one (G.phase.jet q θ).zeta) q -
      (1/2:ℝ) • G.phase.nabla θ (logSlope G.phase θ) q := by
  have h := MassiveShear.nabla_sub (P := G.phase) (θ := θ) (p := q)
    (screen_tensor (zeta_screen G.phase) (mem_univ θ))
    (screen_tensor (MassiveShear.ScreenField.const_smul G.logSlope_screen (1/2)) (mem_univ θ)) hq
  refine h.trans (congrArg (_ - ·) (ContinuousMultilinearMap.ext fun m => ?_))
  exact DFunLike.congr_fun (PositivePhase.DP_const_smul (P := G.phase) hq (mem_univ θ)
    G.logSlope_screen (1/2) (G.phase.proj q θ (m 0))) (Fin.tail m)

/-- The lengths in the first-geometry data. The one of `∇_PΞ` is estimated by those of `∇_Pζ` and
`∇_P(d_P log b)`. -/
theorem slopeSize_eq (θ : Sphere) : G.slopeSize .Ntau q θ = G.slope .Ntau q θ ∧
    G.slopeSize .dPtau q θ = G.slope .dPtau q θ ∧
    G.slopeSize .nablaChi q θ = G.slope .nablaChi q θ ∧
    G.slopeSize .nablaXi q θ ≤ G.slope .nablaZeta q θ + 1/2 * slopeScreen G.phase θ q ∧
    G.slopeSize .dPk q θ = G.slope .dPk q θ := by
  refine ⟨G.len_scalar hq _,rfl,G.nabla_length hq (chi_screen G.phase) θ,?_,rfl⟩
  have h : G.slopeSize .nablaXi q θ =
      G.phase.size q θ (G.phase.nabla θ (fun q => G.torsionForm q θ) q) :=
    G.nabla_length hq G.torsionForm_screen θ
  rw [h,G.nabla_torsionForm hq]
  refine (G.phase.size_sub _ _).trans (add_le_add le_rfl ?_)
  rw [G.phase.size_smul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  rfl

end Slab

/-! ### The derivatives in the rows -/

/-- On screen vectors the slice derivative of the zero extension of a screen tensor is the
intrinsic derivative of the sections. -/
theorem sliceD_nabla {r : ℕ} {B : Event → Space [×r]→L[ℝ] ℝ} {F : Event → Event [×r]→L[ℝ] ℝ}
    {θ : Sphere} (hB : SmoothSlots (Time.Domain.closedInterval G.pos) B)
    (h : ∀ q : Event, q.1 ∈ Icc 0 S →
      PhaseSlab.slots (B q) (.id ℝ ℝ) = AngularGeometry.pull (G.phase.proj q θ) (F q))
    {q : Event} (hq : q.1 ∈ Icc 0 S) {X : Space} (hX : projN G.phase q θ X = X) :
    Canonical.sliceD G.slab q B X (fun _ => X) =
      Canonical.spatialSlots (G.phase.nabla θ F q) fun _ => X := by
  have h₁ := PhaseSlab.covS_component (D := G.slab) hB hq ((0:ℝ),X) (.id ℝ ℝ) fun _ => X
  have h₂ : G.phase.proj q θ ((0:ℝ),X) = ((0:ℝ),X) :=
    (PhaseSlab.proj_slice G.phase X).trans (congrArg (Prod.mk 0) hX)
  refine h₁.trans ?_
  rw [G.slab.covT_congr h hq]
  change _ = G.slab.covT q (fun q => AngularGeometry.pull (G.phase.proj q θ) (F q))
    (G.phase.proj q θ ((0:ℝ),X)) fun _ => G.phase.proj q θ ((0:ℝ),X)
  rw [h₂]

/-- The zero extensions of `χ` and `Ξ` are the projected extensions of the screen tensors. -/
theorem screen_slots {q : Event} (hq : q.1 ∈ Icc 0 S) (θ : Sphere) :
    PhaseSlab.slots (two (Canonical.chi G.phase q θ)) (.id ℝ ℝ) =
      AngularGeometry.pull (G.phase.proj q θ) (two (G.phase.jet q θ).chi) ∧
    PhaseSlab.slots (one (Canonical.Xi G.phase q θ)) (.id ℝ ℝ) =
      AngularGeometry.pull (G.phase.proj q θ) (G.torsionForm q θ) := by
  have hl := G.phase.laws hq (mem_univ θ)
  have h (X : Event) : G.phase.proj q θ ((0:ℝ),X.2) = G.phase.proj q θ X := by
    rw [PhaseSlab.proj_snd G.phase hq,PhaseSlab.proj_snd G.phase hq]
  constructor
  · ext m
    change (G.phase.jet q θ).chi ((0:ℝ),(m 0).2) ((0:ℝ),(m 1).2) =
      (G.phase.jet q θ).chi (G.phase.proj q θ (m 0)) (G.phase.proj q θ (m 1))
    rw [← hl.chi_proj_left,← hl.chi_proj_right]
    exact congrArg₂ (fun X Y => (G.phase.jet q θ).chi X Y) (h (m 0)) (h (m 1))
  · ext m
    change Canonical.Xi G.phase q θ (m 0).2 = (G.phase.jet q θ).zeta (G.phase.proj q θ (m 0)) -
      (1/2:ℝ) * logSlope G.phase θ q fun i => G.phase.proj q θ (m i)
    rw [Canonical.Xi_eq G.phase hq (mem_univ θ),logSlope_eq,← hl.zeta_proj,← hl.kappa_proj]
    change 1/2 * ((G.phase.jet q θ).zeta (G.phase.proj q θ ((0:ℝ),(m 0).2)) +
      (G.phase.jet q θ).kappa (G.phase.proj q θ ((0:ℝ),(m 0).2))) = _ - (1/2:ℝ) *
        ((G.phase.jet q θ).zeta (G.phase.proj q θ (m 0)) -
          (G.phase.jet q θ).kappa (G.phase.proj q θ (m 0)))
    rw [h]
    ring

/-- The derivatives in the five rows are values of the arrays on `V`, which is tangent to the
section of the first angle, and on `U`, which is tangent to the one of the second angle. -/
theorem slope_values {q : Event} (hq : q.1 ∈ Icc 0 S) (θ θ' : Sphere) :
    diff (E := Space) (Time.Domain.closedInterval G.pos) (fun r => PhaseSlab.tau G.phase r θ) q
        ((0:ℝ),Canonical.V G.phase q θ θ') =
      G.slopeTensor .dPtau q θ (fun _ => Canonical.V G.phase q θ θ') ∧
    Canonical.sliceD G.slab q (fun r => two (Canonical.chi G.phase r θ'))
        (Canonical.U G.phase q θ θ') (fun _ => Canonical.U G.phase q θ θ') =
      G.slopeTensor .nablaChi q θ' (fun _ => Canonical.U G.phase q θ θ') ∧
    Canonical.sliceD G.slab q (fun r => one (Canonical.Xi G.phase r θ'))
        (Canonical.U G.phase q θ θ') (fun _ => Canonical.U G.phase q θ θ') =
      G.slopeTensor .nablaXi q θ' (fun _ => Canonical.U G.phase q θ θ') := by
  have h := Canonical.angle_projections G.phase hq (mem_univ θ) (mem_univ θ')
  have h₂ (T : Space [×2+1]→L[ℝ] ℝ) (X : Space) : T (fun _ : Fin (2+1) => X) =
      T fun _ : Fin (SlopeArray.rank .nablaChi) => X := rfl
  have h₃ (T : Space [×1+1]→L[ℝ] ℝ) (X : Space) : T (fun _ : Fin (1+1) => X) =
      T fun _ : Fin (SlopeArray.rank .nablaXi) => X := rfl
  refine ⟨?_,?_,?_⟩
  · exact congrArg (fun v => diff (E := Space) (Time.Domain.closedInterval G.pos)
      (fun r => PhaseSlab.tau G.phase r θ) q (0,v)) h.2.1.symm
  · exact (G.sliceD_nabla (Canonical.smooth_chi G.phase (mem_univ θ'))
      (fun p hp => (G.screen_slots hp θ').1) hq h.2.2.1).trans
        ((h₂ _ _).trans (G.slopeTensor_chi q θ' fun _ => Canonical.U G.phase q θ θ').symm)
  · exact (G.sliceD_nabla (Canonical.smooth_Xi G.phase (mem_univ θ'))
      (fun p hp => (G.screen_slots hp θ').2) hq h.2.2.1).trans
        ((h₃ _ _).trans (G.slopeTensor_Xi q θ' fun _ => Canonical.U G.phase q θ θ').symm)

end ChartedSlab

/-! ### Own norms -/

/-- The own `L²` norms of the arrays, with the bound of `∇_P(d_P log b)`. -/
theorem GeometryPair.slope_own {κ : GeometryConstants} {G : ChartedSlab S Kg}
    (P : GeometryPair κ G) (m : Fin 2) {Cl : ℝ}
    (h : G.own (P.B m) 2 (fun q θ => slopeScreen G.phase θ q) ≤ ENNReal.ofReal (Cl * P.symbol.η))
    (Z : SlopeArray) :
    G.own (P.B m) 2 (G.slopeSize Z) ≤ ENNReal.ofReal ((κ.K₁ + |Cl|) * P.symbol.η) := by
  have hη := P.symbol.η_mem.1.le
  have h₀ {Z : SlopeField} {X : Event → Sphere → ℝ}
      (hX : ∀ q : Event, q.1 ∈ Icc 0 S → ∀ θ, X q θ = G.slope Z q θ) :
      G.own (P.B m) 2 X ≤ ENNReal.ofReal ((κ.K₁ + |Cl|) * P.symbol.η) :=
    ((G.own_mono fun q hq θ _ => (congrArg _ (hX q hq θ)).le).trans
      ((P.geometry m).slope Z)).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _)) hη))
  cases Z with
  | Ntau => exact h₀ fun q hq θ => (G.slopeSize_eq hq θ).1
  | dPtau => exact h₀ fun q hq θ => (G.slopeSize_eq hq θ).2.1
  | nablaChi => exact h₀ fun q hq θ => (G.slopeSize_eq hq θ).2.2.1
  | dPk => exact h₀ fun q hq θ => (G.slopeSize_eq hq θ).2.2.2.2
  | nablaXi =>
    have hb {r : ℕ} {F : Event → Sphere → Event [×r]→L[ℝ] ℝ} (hF : G.phase.ScreenField F) :
        JointBorel S fun q θ => G.phase.size q θ (G.phase.nabla θ (fun q => F q θ) q) := by
      refine JointBorel.congr (Y := fun q θ => ‖(WithLp.toLp 2 fun I =>
        ((G.phase.nabla θ (fun q => F q θ) q fun i => ((0:ℝ),P.frame.basis q (I i)) : ℝ) : ℂ) :
          Slots (r+1))‖) (measurable_norm.comp (G.tensor_borel P.frame hF.nabla.smooth))
            fun q hq θ => ?_
      rw [← G.nabla_length hq hF,Canonical.len_frame (D := G.slab) hq (P.frame.ortho q hq),
        EuclideanSpace.norm_eq]
      refine congrArg Real.sqrt (Finset.sum_congr rfl fun I _ => ?_)
      exact congrArg (· ^ 2) (Complex.norm_real _).symm
    have h₁ : JointBorel S fun q θ => G.slope .nablaZeta q θ := hb (zeta_screen G.phase)
    have h₂ : JointBorel S fun q θ => slopeScreen G.phase θ q := hb G.logSlope_screen
    have h₃ := G.own_split (B := P.B m) (d := 2) (X := G.slopeSize .nablaXi) h₁ h₂
      (by norm_num) fun q hq θ _ => by
        have a₁ := (G.slopeSize_eq hq θ).2.2.2.1
        have a₂ : 0 ≤ G.slope .nablaZeta q θ := G.phase.size_nonneg _
        have a₃ : 0 ≤ slopeScreen G.phase θ q := G.phase.size_nonneg _
        have a₄ : 0 ≤ G.slopeSize .nablaXi q θ := Canonical.len_nonneg _
        rw [Real.enorm_eq_ofReal a₂,Real.enorm_eq_ofReal a₃,Real.enorm_eq_ofReal a₄,
          ← ENNReal.ofReal_add a₂ a₃]
        exact ENNReal.ofReal_le_ofReal (by linarith)
    refine h₃.trans ((add_le_add ((P.geometry m).slope .nablaZeta) (h.trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self Cl) hη)))).trans_eq ?_)
    rw [← ENNReal.ofReal_add (mul_nonneg P.K₁_pos.le hη) (mul_nonneg (abs_nonneg _) hη),add_mul]

end Curvature.Aggregation.CapInputs
