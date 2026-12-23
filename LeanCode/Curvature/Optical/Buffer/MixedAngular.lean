import Curvature.Optical.Buffer.RoundTensors
import Curvature.Weighted.Products.Basic

/-!
# Mixed spatial and angular derivatives of low order

For `st:fd115-1:exterior-input`. A spatial derivative commutes with the angular differential, by the
symmetry of the second derivative of the extension in the angle. The mixed derivatives of the
exterior estimates are expressed for no spatial derivative, one spatial derivative and no angular
derivative.
-/

open Filter Module Set Manifold
open scoped ContDiff Manifold Topology RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

namespace Curvature.Optical.Buffer

open Angular (Space Sphere planeAt)
open Dispersive (angularD)
open Exterior.RoundJets (joint)
open Initial.CapArea (Frame)
open Initial.Cap.Outer (Pair lift)
open Initial.Coercivity (radial radial_unit)
open PhaseSlab (length₁)
open Sobolev (axis MultiIndex coordinateDirections directional)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {θ : Sphere}
    {F : Space × Sphere → V} {O : Set Space} {x : Space}

/-- A spatial derivative commutes with the angular differential. -/
theorem angular_partial (ho : IsOpen O) (hF : ContDiffOn ℝ ∞ (lift F) (O ×ˢ ({0} : Set Space)ᶜ))
    (hx : x ∈ O) (u : Space) (v : planeAt θ) {w : Fin 1 → Space} (hw : w 0 = v.val) :
    angularD (fun ν => fderiv ℝ (fun y => F (y,ν)) x u) θ v =
      fderiv ℝ (fun y => joint F 1 (y,θ.val)) x u w := by
  have h0 := ne_zero_of_mem_unit_sphere θ
  have hs : IsOpen (O ×ˢ ({0} : Set Space)ᶜ) := ho.prod isClosed_singleton.isOpen_compl
  have hm : (x,θ.val) ∈ O ×ˢ ({0} : Set Space)ᶜ := ⟨hx,h0⟩
  have hc := hF.contDiffAt (hs.mem_nhds hm)
  have h2 : (1:WithTop ℕ∞) + 1 ≤ ∞ := by
    rw [one_add_one_eq_two]
    exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2
  have hd : DifferentiableAt ℝ (fderiv ℝ (lift F)) (x,θ.val) :=
    (hc.fderiv_right h2).differentiableAt one_ne_zero
  have hsym : IsSymmSndFDerivAt ℝ (lift F) (x,θ.val) :=
    (hc.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).isSymmSndFDerivAt
      (n := 2) (by rw [minSmoothness_of_isRCLikeNormedField])
  have hdiff {q : Pair} (hq : q ∈ O ×ˢ ({0} : Set Space)ᶜ) : DifferentiableAt ℝ (lift F) q :=
    (hF.contDiffAt (hs.mem_nhds hq)).differentiableAt (by simp)
  let g : Space → V := fun z => fderiv ℝ (lift F) (x,z) (u,0)
  have h3 (ν : Sphere) : fderiv ℝ (fun y => F (y,ν)) x u = g ν.val := by
    have h1 : (fun y => F (y,ν)) = lift F ∘ fun y => (y,ν.val) := funext fun y => by
      change F (y,ν) = F (y,radial ν.val)
      rw [radial_unit]
    have h5 : HasFDerivAt (fun y : Space => (y,ν.val)) (ContinuousLinearMap.inl ℝ Space Space) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const ν.val x)
    rw [h1,((hdiff (q := (x,ν.val))
      ⟨hx,ne_zero_of_mem_unit_sphere ν⟩).hasFDerivAt.comp x h5).fderiv]
    rfl
  have h4 : ∀ y ∈ O, joint F 1 (y,θ.val) w = fderiv ℝ (lift F) (y,θ.val) (0,v.val) :=
    fun y hy => by
      have h5 : HasFDerivAt (fun z : Space => (y,z))
          (ContinuousLinearMap.inr ℝ Space Space) θ.val :=
        (hasFDerivAt_const y θ.val).prodMk (hasFDerivAt_id θ.val)
      change Exterior.RoundJets.angular (fun p => F (y,p)) 1 θ.val w = _
      rw [Exterior.RoundJets.angular_first,hw]
      change fderiv ℝ (lift F ∘ fun z => (y,z)) θ.val v.val = _
      rw [((hdiff (q := (y,θ.val)) ⟨hy,h0⟩).hasFDerivAt.comp θ.val h5).fderiv]
      rfl
  have hg : HasFDerivAt g ((ContinuousLinearMap.apply ℝ V (u,(0:Space))).comp
      ((fderiv ℝ (fderiv ℝ (lift F)) (x,θ.val)).comp (.inr ℝ Space Space))) θ.val := by
    have h5 : HasFDerivAt (fun z : Space => (x,z)) (ContinuousLinearMap.inr ℝ Space Space) θ.val :=
      (hasFDerivAt_const x θ.val).prodMk (hasFDerivAt_id θ.val)
    exact (ContinuousLinearMap.apply ℝ V (u,(0:Space))).hasFDerivAt.comp θ.val
      (HasFDerivAt.comp (f := fun z : Space => (x,z)) (g := fderiv ℝ (lift F)) θ.val
        hd.hasFDerivAt h5)
  have h6 : angularD (fun ν => fderiv ℝ (fun y => F (y,ν)) x u) θ v =
      fderiv ℝ (fderiv ℝ (lift F)) (x,θ.val) (0,v.val) (u,0) := by
    have h7 := Dispersive.angularD_comp (A := g) (f := fun ν : Sphere => (ν : Space))
      hg.differentiableAt ((PhaseSlab.position_smooth θ).mdifferentiableAt (by simp)) v
    rw [PhaseSlab.angularD_position,hg.fderiv] at h7
    rw [show (fun ν => fderiv ℝ (fun y => F (y,ν)) x u) = g ∘ fun ν : Sphere => (ν : Space) from
      funext h3]
    exact h7
  have hj : DifferentiableAt ℝ (fun y => joint F 1 (y,θ.val)) x := by
    have h5 := (Exterior.RoundJets.joint_smooth hs hF 1).contDiffAt (hs.mem_nhds hm)
    exact (h5.comp x (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
  have h8 : fderiv ℝ (fun y => joint F 1 (y,θ.val)) x u w =
      fderiv ℝ (fderiv ℝ (lift F)) (x,θ.val) (u,0) (0,v.val) := by
    have h5 : HasFDerivAt (fun y : Space => (y,θ.val)) (ContinuousLinearMap.inl ℝ Space Space) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const θ.val x)
    have h7 : HasFDerivAt (fun y => fderiv ℝ (lift F) (y,θ.val) (0,v.val))
        ((ContinuousLinearMap.apply ℝ V ((0:Space),v.val)).comp
          ((fderiv ℝ (fderiv ℝ (lift F)) (x,θ.val)).comp (.inl ℝ Space Space))) x :=
      (ContinuousLinearMap.apply ℝ V ((0:Space),v.val)).hasFDerivAt.comp x
        (HasFDerivAt.comp (f := fun y : Space => (y,θ.val)) (g := fderiv ℝ (lift F)) x
          hd.hasFDerivAt h5)
    have h9 : HasFDerivAt (fun y => joint F 1 (y,θ.val) w)
        ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Space) V w).comp
          (fderiv ℝ (fun y => joint F 1 (y,θ.val)) x)) x :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Space) V w).hasFDerivAt.comp x
        hj.hasFDerivAt
    have h10 := h9.unique (h7.congr_of_eventuallyEq
      (eventually_of_mem (ho.mem_nhds hx) h4))
    exact DFunLike.congr_fun h10 u
  rw [h6,h8]
  exact (hsym _ _).symm

theorem mixed_none (F : Space × Sphere → V) (k : ℕ) (x : Space) (θ : Sphere) :
    Exterior.RoundJets.mixed F 0 k x θ =
      Exterior.RoundJets.angular (fun ν => F (x,ν)) k θ.val := by
  rw [Exterior.RoundJets.mixed,Sobolev.coordinateDirections_zero]
  rfl

theorem mixed_unit (F : Space × Sphere → V) (i : Fin 3) (k : ℕ) (x : Space) (θ : Sphere) :
    Exterior.RoundJets.mixed F (Mixed.unitIndex i) k x θ =
      fderiv ℝ (fun y => joint F k (y,θ.val)) x (axis i) := by
  rw [Exterior.RoundJets.mixed,Weighted.coordinateDirections_unit]
  rfl

/-- Without angular derivatives the length is the norm of the Cartesian derivative. -/
theorem mixed_cartesian (ho : IsOpen O)
    (hF : ContDiffOn ℝ ∞ (lift F) (O ×ˢ ({0} : Set Space)ᶜ)) (hx : x ∈ O) (γ : MultiIndex 3)
    (b : Frame θ) : Exterior.RoundJets.length b (Exterior.RoundJets.mixed F γ 0 x θ) =
      ‖directional (coordinateDirections γ) (fun y => F (y,θ)) x‖ := by
  let E := (continuousMultilinearCurryFin0 ℝ Space V).symm.toContinuousLinearEquiv
    |>.toContinuousLinearMap
  have hs : IsOpen (O ×ˢ ({0} : Set Space)ᶜ) := ho.prod isClosed_singleton.isOpen_compl
  have hl : ContDiffOn ℝ ∞ (fun y => F (y,θ)) O := by
    refine (hF.comp (contDiffOn_id.prodMk contDiffOn_const) fun y hy =>
      ⟨hy,ne_zero_of_mem_unit_sphere θ⟩).congr fun y _ => ?_
    change _ = F (y,radial θ.val)
    rw [radial_unit]
  have h1 : (fun y => joint F 0 (y,θ.val)) = E ∘ fun y => F (y,θ) := funext fun y => by
    rw [Exterior.RoundJets.joint_zero]
    change E (F (y,radial θ.val)) = E (F (y,θ))
    rw [radial_unit]
  let v := coordinateDirections γ
  have hv : ContDiffOn ℝ v.length (fun y => F (y,θ)) O := hl.of_le (by exact_mod_cast le_top)
  have h2 := Sobolev.directional_eq_iteratedFDeriv ho hv le_rfl v.get hx
  have h3 := Sobolev.directional_eq_iteratedFDeriv ho (E.contDiff.comp_contDiffOn hv) le_rfl
    v.get hx
  rw [List.ofFn_get] at h2 h3
  have h4 : Exterior.RoundJets.mixed F γ 0 x θ = E (directional v (fun y => F (y,θ)) x) := by
    change directional v (fun y => joint F 0 (y,θ.val)) x = _
    rw [h1,h2,h3]
    exact DFunLike.congr_fun (E.iteratedFDeriv_comp_left
      (hv.contDiffAt (ho.mem_nhds hx)) le_rfl) v.get
  rw [h4,Exterior.RoundJets.length,Fintype.sum_unique,Real.sqrt_sq (norm_nonneg _)]
  rfl

/-- The first Cartesian derivatives. -/
theorem cartesianPartials_one (f : Space → V) (x : Space) : cartesianPartials 1 f x =
    √(∑ i, ‖fderiv ℝ f x (axis i)‖ ^ 2) := by
  rw [cartesianPartials,← (Equiv.funUnique (Fin 1) (Fin 3)).symm.sum_comp]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => ?_)
  rw [iteratedFDeriv_one_apply]
  rfl

theorem cartesianPartials_zero (f : Space → V) (x : Space) : cartesianPartials 0 f x = ‖f x‖ := by
  rw [cartesianPartials,Fintype.sum_unique,iteratedFDeriv_zero_apply,Real.sqrt_sq (norm_nonneg _)]

end Curvature.Optical.Buffer
