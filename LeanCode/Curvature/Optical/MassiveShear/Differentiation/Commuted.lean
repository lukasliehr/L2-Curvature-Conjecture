import Curvature.Optical.MassiveShear.Differentiation.Equation

/-!
# The differentiated block equation in the domain

For `st:a19-massive-shear:differentiation`. The pointwise equation `(D+i)U = F_τ` is differentiated
in the direction `bN` and in the angle. The derivatives of `U` belong to the domain of the block,
the derivatives of `F_τ` are square integrable, and hence so are the commutator terms.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open Angular (Sphere Space)
open AngularGeometry.PositivePhase (preferred_angle DP_stf dang_stf DP_slice)
open IsManifold (chart_mem_maximalAtlas)
open Heat.Parameter (Time)
open Massive (W₂ block₂ Area)
open Sharp (X)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000

/-! ### The commutators with the block -/


section Source

variable {S : ℝ} (G : Geometry S)

/-- The tensor `2^{-1/2}d_Pτ` of rank one. -/
def Geometry.sourceT (p : ℝ × Space) (θ : Sphere) : (ℝ × Space) [×1]→L[ℝ] ℝ :=
  AngularGeometry.one (G.sourceForm p θ)

theorem Geometry.sourceT_screen : G.phase.ScreenField G.sourceT :=
  ScreenField.const_smul (gradP_screen (PhaseSlab.joint_tau G.phase)) (√2)⁻¹

/-- The commutator `[D_{bN},D](X,V)` of the radial derivative with the block, on real tensors. -/
def Geometry.radialBracket (X₂ : ℝ × Space → Sphere → (ℝ × Space) [×2]→L[ℝ] ℝ)
    (X₁ : ℝ × Space → Sphere → (ℝ × Space) [×1]→L[ℝ] ℝ) (p : ℝ × Space) (θ : Sphere) :
    ((ℝ × Space) [×2]→L[ℝ] ℝ) × ((ℝ × Space) [×1]→L[ℝ] ℝ) :=
  contraction G.phase p θ (radialCommutator G.phase X₂ p θ) (radialCommutator G.phase X₁ p θ)

/-- The commutator `[D_ω,D](X,V)` of an angular derivative with the block, on real tensors. -/
def Geometry.angularBracket (X₂ : ℝ × Space → Sphere → (ℝ × Space) [×2]→L[ℝ] ℝ)
    (X₁ : ℝ × Space → Sphere → (ℝ × Space) [×1]→L[ℝ] ℝ) (p : ℝ × Space) (θ : Sphere)
    (ν : TangentSpace 𝓘(ℝ,X) θ) :
    ((ℝ × Space) [×2]→L[ℝ] ℝ) × ((ℝ × Space) [×1]→L[ℝ] ℝ) :=
  contraction G.phase p θ (angularCommutator G.phase X₂ p θ ν)
    (angularCommutator G.phase X₁ p θ ν)

variable (P : Patch)

/-- The array of `2^{-1/2}d_Pτ`. -/
def Geometry.sourceTA (z : ℝ × Space × X) : (ℝ × Space) [×1]→L[ℝ] ℝ :=
  AngularGeometry.one ((√2)⁻¹ • ((sx (G.tauA P) z).comp (G.projA P z)).comp (.snd ℝ ℝ Space))

variable {G}

theorem Geometry.Exterior.sourceTA (h : G.Exterior) (hc : G.Coordinates) :
    Symbol (G.box P.toWindow) (5/2) (G.sourceTA P) := by
  have h₁ := ((h.tauA P hc).dx.clm_comp (h.projA_zero P hc)).cast (s' := 5/2) (by norm_num)
  have h₂ := (h₁.post ((ContinuousLinearMap.compL ℝ (ℝ × Space) Space ℝ).flip
    (.snd ℝ ℝ Space))).const_smul (√2)⁻¹
  exact (h₂.post AngularGeometry.one).congr fun _ _ => rfl

theorem Geometry.sourceTA_eq (h : G.Exterior) (hc : G.Coordinates) {z : ℝ × Space × X}
    (hz : z.1 ∈ Icc 0 S) (hk : z.2.2 ∈ P.W) : fieldA P G.sourceT z = G.sourceTA P z := by
  obtain ⟨t,x,ϑ⟩ := z
  refine congrArg AngularGeometry.one (ContinuousLinearMap.ext fun Y => ?_)
  have hp : G.phase.proj (t,x) (P.ang ϑ) Y = (0,G.projA P (t,x,ϑ) Y.2) :=
    DFunLike.congr_fun (slotProj_eq P hz x ϑ) Y
  refine congrArg ((√2)⁻¹ * ·) ?_
  change fderivWithin ℝ (fun q => PhaseSlab.tau G.phase q (P.ang ϑ)) (ClosedData.cylinder 0 S Space)
    (t,x) (G.phase.proj (t,x) (P.ang ϑ) Y) = sx (G.tauA P) (t,x,ϑ) (G.projA P (t,x,ϑ) Y.2)
  rw [hp]
  have h₁ := ((h.tau_contDiffOn hc (P.ang ϑ)) (t,x) ⟨hz,mem_univ _⟩).differentiableWithinAt
    (by simp)
  have h₂ : HasFDerivAt (fun y => PhaseSlab.tau G.phase (t,y) (P.ang ϑ))
      ((fderivWithin ℝ (fun q => PhaseSlab.tau G.phase q (P.ang ϑ))
        (ClosedData.cylinder 0 S Space) (t,x)).comp (.inr ℝ ℝ Space)) x :=
    hasFDerivWithinAt_univ.mp (h₁.hasFDerivWithinAt.comp (f := fun y => (t,y)) (s := univ) x
      (hasFDerivAt_prodMk_right t x).hasFDerivWithinAt fun y _ => ⟨hz,mem_univ _⟩)
  have h₃ := (Symbol.at_time (h.tauA P hc).smooth hz x hk).differentiableAt (by simp)
  have h₄ : HasFDerivAt (fun y => PhaseSlab.tau G.phase (t,y) (P.ang ϑ))
      (sx (G.tauA P) (t,x,ϑ)) x :=
    HasFDerivAt.comp (g := fun q : Space × X => G.tauA P (t,q)) (f := fun y => (y,ϑ)) x
      h₃.hasFDerivAt (hasFDerivAt_prodMk_left x ϑ)
  exact DFunLike.congr_fun (h₂.unique h₄) (G.projA P (t,x,ϑ) Y.2)

end Source

/-! ### The derivatives of the equation -/

section Derivatives

variable {K : ℝ} {T : Thresholds K} {prof : Heat.Profiles} {S h η : ℝ}
    {D : Prepared K T prof S h η} {U : ℝ × Space → Sphere → (ℝ × Space) [×2]→L[ℝ] ℝ}
    {Z : ℝ × Space → Sphere → (ℝ × Space) [×1]→L[ℝ] ℝ} (H : D.Split U Z) (v : ℝ) (θ : Sphere)
    (t : Time S)
include H

theorem Prepared.Split.radial_stf (x : Space) :
    (D.phase.jet (t.val,x) θ).stf (radialD D.phase (D.at U t) (t.val,x) θ) =
      radialD D.phase (D.at U t) (t.val,x) θ := by
  have hu := (H.fields t).1
  have hθ : θ ∈ (univ : Set Sphere) := mem_univ θ
  have h₁ := DP_stf (P := D.phase) (p := (t.val,x)) t.property hθ hu (radial D.phase θ (t.val,x))
  refine h₁.symm.trans (DP_slice t.property hθ
    (hu.stf.smooth.comp (chart_mem_maximalAtlas θ) (preferred_angle hθ))
    (hu.smooth.comp (chart_mem_maximalAtlas θ) (preferred_angle hθ))
    (fun x => H.at_stf t x θ) (smul_zero _))

theorem Prepared.Split.angular_stf (ν : TangentSpace 𝓘(ℝ,X) θ) (x : Space) :
    (D.phase.jet (t.val,x) θ).stf (D.phase.dang (t.val,x) (D.at U t (t.val,x)) θ ν) =
      D.phase.dang (t.val,x) (D.at U t (t.val,x)) θ ν := by
  have h₁ := dang_stf (P := D.phase) (p := (t.val,x)) t.property (mem_univ θ) ν (H.fields t).1
  rw [← h₁,funext fun θ => H.at_stf t x θ]

/-- The derivative of the block equation in the direction `bN`, in real tensors. -/
theorem Prepared.Split.radial_equation (x : Space) :
    (blockExpr D.phase θ (fun p => radialD D.phase (D.at U t) p θ)
        (fun p => radialD D.phase (D.at Z t) p θ) (t.val,x)).1 =
      radialD D.phase (D.at U t) (t.val,x) θ -
        (D.radialBracket (D.at U t) (D.at Z t) (t.val,x) θ).1 ∧
    (blockExpr D.phase θ (fun p => radialD D.phase (D.at U t) p θ)
        (fun p => radialD D.phase (D.at Z t) p θ) (t.val,x)).2 =
      radialD D.phase D.sourceT (t.val,x) θ - radialD D.phase (D.at Z t) (t.val,x) θ -
        (D.radialBracket (D.at U t) (D.at Z t) (t.val,x) θ).2 := by
  obtain ⟨hu,hz⟩ := H.fields t
  obtain ⟨h₁,h₂⟩ := blockExpr_screen hu hz
  have hθ : θ ∈ (univ : Set Sphere) := mem_univ θ
  have hr : (radial D.phase θ (t.val,x)).1 = 0 := smul_zero _
  have hd := ScreenField.sub D.sourceT_screen hz
  have he₁ := DP_slice (P := D.phase) (x := x) t.property hθ
    (h₁.smooth.comp (chart_mem_maximalAtlas θ) (preferred_angle hθ))
    (hu.smooth.comp (chart_mem_maximalAtlas θ) (preferred_angle hθ))
    (fun x => (H.real_equation θ t x).1) hr
  have he₂ := (DP_slice (P := D.phase) (x := x) t.property hθ
    (h₂.smooth.comp (chart_mem_maximalAtlas θ) (preferred_angle hθ))
    (hd.smooth.comp (chart_mem_maximalAtlas θ) (preferred_angle hθ))
    (fun x => eq_sub_of_add_eq (H.real_equation θ t x).2) hr).trans
      (ScreenTensor.DP_sub (screen_tensor D.sourceT_screen hθ) (screen_tensor hz hθ)
        (p := (t.val,x)) t.property _)
  have h₃ := radial_block (P := D.phase) (p := (t.val,x)) t.property hθ hu hz
  rw [he₁,he₂] at h₃
  obtain ⟨h₄,h₅⟩ := components_sub h₃
  exact ⟨h₄.trans (congrArg₂ (· - ·) rfl rfl),h₅.trans (congrArg₂ (· - ·) rfl rfl)⟩

/-- The angular derivative of the block equation at a fixed point, in real tensors. -/
theorem Prepared.Split.angular_equation (ν : TangentSpace 𝓘(ℝ,X) θ) (x : Space) :
    (blockExpr D.phase θ (fun p => D.phase.dang p (D.at U t p) θ ν)
        (fun p => D.phase.dang p (D.at Z t p) θ ν) (t.val,x)).1 =
      D.phase.dang (t.val,x) (D.at U t (t.val,x)) θ ν -
        (D.angularBracket (D.at U t) (D.at Z t) (t.val,x) θ ν).1 ∧
    (blockExpr D.phase θ (fun p => D.phase.dang p (D.at U t p) θ ν)
        (fun p => D.phase.dang p (D.at Z t p) θ ν) (t.val,x)).2 =
      D.phase.dang (t.val,x) (D.sourceT (t.val,x)) θ ν -
          D.phase.dang (t.val,x) (D.at Z t (t.val,x)) θ ν -
        (D.angularBracket (D.at U t) (D.at Z t) (t.val,x) θ ν).2 := by
  obtain ⟨hu,hz⟩ := H.fields t
  have hθ : θ ∈ (univ : Set Sphere) := mem_univ θ
  have h₃ := angular_block (P := D.phase) (p := (t.val,x)) t.property hθ ν hu hz
  have he₁ : (fun θ => (blockExpr D.phase θ (fun p => D.at U t p θ) (fun p => D.at Z t p θ)
      (t.val,x)).1) = D.at U t (t.val,x) := funext fun θ => (H.real_equation θ t x).1
  have he₂ : (fun θ => (blockExpr D.phase θ (fun p => D.at U t p θ) (fun p => D.at Z t p θ)
      (t.val,x)).2) = fun θ => D.sourceT (t.val,x) θ - D.at Z t (t.val,x) θ :=
    funext fun θ => eq_sub_of_add_eq (H.real_equation θ t x).2
  rw [he₁,he₂,ScreenField.dang_sub D.sourceT_screen hz (p := (t.val,x)) t.property hθ ν] at h₃
  obtain ⟨h₄,h₅⟩ := components_sub h₃
  exact ⟨h₄.trans (congrArg₂ (· - ·) rfl rfl),h₅.trans (congrArg₂ (· - ·) rfl rfl)⟩

/-! ### The derivatives in the domain of the block -/

/-- `D_{bN}U` belongs to the domain of the block. -/
theorem Prepared.Split.radial_domain : D.InDomain v θ t ((D.sheet v θ t).skew
    (fun p => radialD D.phase (D.at U t) p θ) fun p => radialD D.phase (D.at Z t) p θ) :=
  D.inDomain_skew (H.squares v θ t).2.1.1 (H.squares v θ t).2.1.2
    fun y => H.radial_stf θ t ((D.sheet v θ t).κ y)

/-- `D_ωU` belongs to the domain of the block. -/
theorem Prepared.Split.angular_domain (ν : TangentSpace 𝓘(ℝ,X) θ) :
    D.InDomain v θ t ((D.sheet v θ t).skew (fun p => D.phase.dang p (D.at U t p) θ ν)
      fun p => D.phase.dang p (D.at Z t p) θ ν) :=
  D.inDomain_skew ((H.squares v θ t).2.2 ν).1 ((H.squares v θ t).2.2 ν).2
    fun y => H.angular_stf θ t ν ((D.sheet v θ t).κ y)

/-- `(D+i)D_{bN}U = D_{bN}F_τ - [D_{bN},D]U` pointwise on a cut. -/
theorem Prepared.Split.shifted_radial (y : X) : shifted (D.cut v θ t) ((D.sheet v θ t).skew
    (fun p => radialD D.phase (D.at U t) p θ) fun p => radialD D.phase (D.at Z t) p θ) y =
      (D.sheet v θ t).pair 0 (radialD D.phase D.sourceT ((D.sheet v θ t).Φ y) θ) y -
        (D.sheet v θ t).imagePair
          (D.radialBracket (D.at U t) (D.at Z t) ((D.sheet v θ t).Φ y) θ).1
          (D.radialBracket (D.at U t) (D.at Z t) ((D.sheet v θ t).Φ y) θ).2 y := by
  have h₁ := (D.sheet v θ t).shifted_skew y (H.squares v θ t).2.1.1.tensor
    (H.squares v θ t).2.1.2.tensor fun y => H.radial_stf θ t ((D.sheet v θ t).κ y)
  obtain ⟨h₃,h₄⟩ := H.radial_equation θ t ((D.sheet v θ t).κ y)
  refine h₁.trans ?_
  rw [← Sheet.imagePair_zero,← Sheet.imagePair_sub]
  have hΦ : (t.val,(D.sheet v θ t).κ y) = (D.sheet v θ t).Φ y := rfl
  rw [hΦ] at h₃ h₄
  rw [h₃,h₄]
  refine congrArg₂ (fun A B => (D.sheet v θ t).imagePair A B y) ?_ ?_ <;> abel

/-- `(D+i)D_ωU = D_ωF_τ - [D_ω,D]U` pointwise on a cut. -/
theorem Prepared.Split.shifted_angular (ν : TangentSpace 𝓘(ℝ,X) θ) (y : X) :
    shifted (D.cut v θ t) ((D.sheet v θ t).skew (fun p => D.phase.dang p (D.at U t p) θ ν)
      fun p => D.phase.dang p (D.at Z t p) θ ν) y =
      (D.sheet v θ t).pair 0 (D.phase.dang ((D.sheet v θ t).Φ y)
          (D.sourceT ((D.sheet v θ t).Φ y)) θ ν) y -
        (D.sheet v θ t).imagePair
          (D.angularBracket (D.at U t) (D.at Z t) ((D.sheet v θ t).Φ y) θ ν).1
          (D.angularBracket (D.at U t) (D.at Z t) ((D.sheet v θ t).Φ y) θ ν).2 y := by
  have h₁ := (D.sheet v θ t).shifted_skew y ((H.squares v θ t).2.2 ν).1.tensor
    ((H.squares v θ t).2.2 ν).2.tensor fun y => H.angular_stf θ t ν ((D.sheet v θ t).κ y)
  obtain ⟨h₃,h₄⟩ := H.angular_equation θ t ν ((D.sheet v θ t).κ y)
  refine h₁.trans ?_
  rw [← Sheet.imagePair_zero,← Sheet.imagePair_sub]
  have hΦ : (t.val,(D.sheet v θ t).κ y) = (D.sheet v θ t).Φ y := rfl
  rw [hΦ] at h₃ h₄
  rw [h₃,h₄]
  refine congrArg₂ (fun A B => (D.sheet v θ t).imagePair A B y) ?_ ?_ <;> abel

end Derivatives

section Terms

variable {K : ℝ} {T : Thresholds K} {prof : Heat.Profiles} {S h η : ℝ}
    (D : Prepared K T prof S h η) (v : ℝ) (θ : Sphere) (t : Time S)

/-- `D_ωχ̂` belongs to the domain of the block, as the first component of a pair. -/
theorem Prepared.shear_domain (ν : TangentSpace 𝓘(ℝ,X) θ) :
    D.InDomain v θ t ((D.sheet v θ t).skew (fun p => D.phase.dang p
      (fun θ => AngularGeometry.two (PhaseSlab.chiHat D.phase p θ)) θ ν) fun _ => 0) := by
  refine D.inDomain_skew (D.shear_square v θ t ν) (Sheet.Square.zero _) fun y => ?_
  have hp : ((D.sheet v θ t).Φ y).1 ∈ Icc 0 S := (D.sheet v θ t).time
  have h₁ := dang_stf (P := D.phase) (p := (D.sheet v θ t).Φ y) hp (mem_univ θ) ν
    (chiHat_screen D.phase)
  have h₂ : (fun θ' => (D.phase.jet ((D.sheet v θ t).Φ y) θ').stf
      (AngularGeometry.two (PhaseSlab.chiHat D.phase ((D.sheet v θ t).Φ y) θ'))) = fun θ' =>
        AngularGeometry.two (PhaseSlab.chiHat D.phase ((D.sheet v θ t).Φ y) θ') := by
    funext θ'
    obtain ⟨y',hy⟩ := D.exists_label hp θ'
    have h₃ : (D.sheet (D.phase.u (((D.sheet v θ t).Φ y).1,((D.sheet v θ t).Φ y).2,θ')) θ' t).Φ y' =
        (D.sheet v θ t).Φ y := hy
    have h₄ := (D.sheet (D.phase.u (((D.sheet v θ t).Φ y).1,((D.sheet v θ t).Φ y).2,θ'))
      θ' t).stf_stf y' (chi_screen D.phase)
    rw [h₃] at h₄
    rw [chiHat_stf D.phase hp (mem_univ θ')]
    exact h₄
  rw [h₂] at h₁
  exact h₁.symm

/-- `D_{bN}F_τ` and `D_ωF_τ` are square integrable on every cut together with their gradients. -/
theorem Prepared.source_squares :
    (D.sheet v θ t).Square (fun p => radialD D.phase D.sourceT p θ) ∧
      ∀ ν : TangentSpace 𝓘(ℝ,X) θ,
        (D.sheet v θ t).Square fun p => D.phase.dang p (D.sourceT p) θ ν := by
  obtain ⟨P,hθ,hK⟩ := Patch.exists θ
  have h₁ : P.ang (P.ψ θ) = θ := P.ψ.left_inv hθ
  have hk : P.ψ θ ∈ interior P.K := mem_interior_iff_mem_nhds.mpr hK
  have hs := Geometry.Exterior.sourceTA P D.exterior D.coordinates
  have he (y : Space) (ξ : X) (hξ : ξ ∈ interior P.K) :
      D.sourceT (t.val,y) (P.ang ξ) = D.sourceTA P (t.val,y,ξ) :=
    Geometry.sourceTA_eq P D.exterior D.coordinates (z := (t.val,y,ξ)) t.property
      (P.subset (interior_subset hξ))
  have h₂ := square_radial v D.sourceT_screen he (hs.tame (by norm_num))
    ((hs.drA D.exterior D.coordinates).tame (by norm_num)) hk
  have h₃ := square_angular v D.sourceT_screen he (hs.tame (by norm_num))
    (fun ζ => (hs.daA D.exterior D.coordinates ζ).tame (by norm_num)) hk
  rw [h₁] at h₂ h₃
  exact ⟨h₂,h₃⟩

variable {D v θ t} in
/-- Square integrable covector fields as elements of the second block. -/
theorem Sheet.Square.covector_memLp {T₁ : ℝ × Space → (ℝ × Space) [×1]→L[ℝ] ℝ}
    (h₁ : (D.sheet v θ t).Square T₁) : MemLp (fun y => (D.sheet v θ t).pair 0
      (T₁ ((D.sheet v θ t).Φ y)) y) 2 (D.cut v θ t).area := by
  have h₂ := (D.inDomain_skew (Sheet.Square.zero _) h₁ fun y => by
    simpa using AngularGeometry.Jet.stf_sub (j := D.phase.jet ((D.sheet v θ t).Φ y) θ) 0 0).memLp
  refine (h₂.const_smul Complex.I).ae_eq (.of_forall fun y => ?_)
  rw [Pi.smul_apply]
  refine ((D.sheet v θ t).smul_skewPair y 0 _).trans ?_
  rw [neg_zero,Sheet.imagePair_zero]

end Terms

end Curvature.Optical.MassiveShear
