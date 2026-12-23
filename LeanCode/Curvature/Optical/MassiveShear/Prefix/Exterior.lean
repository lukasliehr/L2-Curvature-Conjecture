import Curvature.Optical.Buffer.Angular.SpatialSize
import Curvature.Optical.MassiveShear.Coefficients.Metric
import Curvature.Optical.MassiveShear.Localized

/-!
# The exterior data of a prepared buffer

For Theorem `st:fd115-2:massive`. A buffer slab with an orientation is a geometry in the sense of
`st:a19-massive-shear:setting`. Its optical charts give the global coordinates there, and the
all-order bounds of `st:fd115-1:exterior-input` give the exterior expansions. The norm of a
multilinear map is at most the square sum of its values on the Cartesian axes, and a coordinate
derivative of the phase error is one entry of the square sum over all ordered derivatives.
-/

open Filter Set Module Manifold
open scoped ContDiff Manifold Topology RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.MassiveShear.Prefix

open AngularGeometry AngularGeometry.NormalSlab
open Angular (Sphere Space)
open Buffer (BufferSlab PreparedBuffer Preparation cartesianPartials coefMatrix roundPartials)
open _root_.Curvature.Chart (Form)
open Exterior (radius enlargedEnvelope)
open Exterior.RoundJets (joint mixed)
open Initial.CapArea (Frame)
open NormalData (Ψ)
open Sobolev (axis MultiIndex)
open Weighted (degree)

section Expansion

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {r : ℕ}

/-- The norm of a multilinear map is at most the square sum of its values on the axes. -/
theorem opNorm_le_axes (T : Space [×r]→L[ℝ] V) :
    ‖T‖ ≤ √(∑ I : Fin r → Fin 3, ‖T fun a => axis (I a)‖ ^ 2) := by
  refine T.opNorm_le_bound (Real.sqrt_nonneg _) fun v => ?_
  have hv (a : Fin r) : v a = ∑ i, v a i • (axis i : Space) := by
    simpa [axis] using ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (v a)).symm
  have h : T v = ∑ I : Fin r → Fin 3, (∏ a, v a (I a)) • T fun a => axis (I a) := by
    conv_lhs => rw [show v = fun a => ∑ i, v a i • (axis i : Space) from funext hv]
    rw [T.map_sum]
    exact Finset.sum_congr rfl fun I _ => T.map_smul_univ _ _
  have hp : √(∑ I : Fin r → Fin 3, |∏ a, v a (I a)| ^ 2) = ∏ a, ‖v a‖ := by
    simp only [sq_abs,← Finset.prod_pow]
    rw [← Fintype.piFinset_univ,← Finset.prod_univ_sum (fun _ => Finset.univ)
      (fun a i => v a i ^ 2),Real.sqrt_prod _ fun a _ => Finset.sum_nonneg fun i _ => sq_nonneg _]
    exact Finset.prod_congr rfl fun a _ => by simp [EuclideanSpace.norm_eq]
  rw [h]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_smul,Real.norm_eq_abs]
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans_eq ?_
  rw [hp,mul_comm]

/-- The derivatives of a field of forms are controlled by those of its Cartesian matrix. -/
theorem iterated_form_le {f : Space → Form Space} (hf : ContDiff ℝ ∞ f) (x : Space) :
    ‖iteratedFDeriv ℝ r f x‖ ≤ cartesianPartials r (fun y => coefMatrix (f y)) x := by
  let L : Form Space →L[ℝ] NormalData.Mat := LinearMap.toContinuousLinearMap Buffer.coefLinear
  have h : iteratedFDeriv ℝ r (fun y => coefMatrix (f y)) x =
      L.compContinuousMultilinearMap (iteratedFDeriv ℝ r f x) :=
    L.iteratedFDeriv_comp_left (hf.contDiffAt) (by exact_mod_cast le_top)
  refine (opNorm_le_axes _).trans (Real.sqrt_le_sqrt (Finset.sum_le_sum fun I _ => ?_))
  rw [h]
  exact pow_le_pow_left₀ (norm_nonneg _) (Buffer.form_le_matrix _) 2

theorem coef_sub_inner (F : Form Space) : coefMatrix (F - innerForm Space) = coefMatrix F - 1 := by
  refine Matrix.ext fun i k => ?_
  have h : innerForm Space (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) i k := by
    rw [innerSL_apply_apply,EuclideanSpace.inner_single_left]
    simp [Matrix.one_apply]
  exact congrArg (F (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) - ·) h

/-- Every multi-index is the multiplicity of an ordered string. -/
theorem exists_string (γ : MultiIndex 3) : ∃ I : Fin (degree γ) → Fin 3,
    Weighted.multiplicity I = γ := by
  let l : List (Fin 3) := (List.finRange 3).flatMap fun i => List.replicate (γ i) i
  have hc (i : Fin 3) : l.count i = γ i := by
    rw [List.count_flatMap,← List.sum_toFinset _ (List.nodup_finRange _)]
    simp [List.count_replicate]
  have hl : l.length = degree γ := by
    rw [List.length_flatMap,← List.sum_toFinset _ (List.nodup_finRange _)]
    simp [degree]
  refine ⟨fun a => l.get (a.cast hl.symm),funext fun i => ?_⟩
  have h : List.ofFn (fun a : Fin (degree γ) => l.get (a.cast hl.symm)) = l := by
    rw [List.ofFn_congr hl.symm]
    exact List.ofFn_get l
  rw [Weighted.multiplicity,h,hc]

end Expansion

section Slab

variable {S Λ A : ℝ} (B : BufferSlab S Λ) (o : B.slab.Oriented)

/-- The geometry of a buffer slab with an orientation. -/
def geometry : Geometry S where
  toOpticalSlab := B.toOpticalSlab
  le_one := B.S_le
  o := o
  vacuum := B.vacuum
  maximal := B.maximal

/-- The comparison of the geometry with the flat metric is the one of the buffer slab. -/
theorem comparison : (geometry B o).Comparison Λ := ⟨B.one_le_Λ,B.lapse,B.lower,B.upper⟩

theorem comparison_base : (comparison B o).base = B := rfl

/-- The optical charts give the global coordinates. -/
theorem coordinates (hB : B.Charts A) : (geometry B o).Coordinates := by
  have hΛ : 0 < Λ := B.Λ_pos
  have hA : 0 ≤ A := zero_le_one.trans hB.one_le
  refine ⟨hB.diffeo,A * √Λ,fun t ht θ x v => ?_⟩
  have h₁ : B.slab.length (t,x) v ≤ √Λ * ‖v‖ := by
    refine (Real.sqrt_le_sqrt (B.upper t ht x v)).trans_eq ?_
    rw [Real.sqrt_mul hΛ.le,Real.sqrt_sq (norm_nonneg v)]
  have h₂ : ‖v‖ ≤ √Λ * B.slab.length (t,x) v := by
    have h := Real.sqrt_le_sqrt ((inv_mul_le_iff₀ hΛ).mp (B.lower t ht x v))
    rwa [Real.sqrt_mul hΛ.le,Real.sqrt_sq (norm_nonneg v)] at h
  constructor
  · refine (hB.forward t ht θ x v).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h₁ hA
  · refine h₂.trans ?_
    rw [mul_comm A,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hB.inverse t ht θ x v) (Real.sqrt_nonneg _)

end Slab

section Prepared

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {P : Preparation p} {S h η I₀ : ℝ}
    (D : PreparedBuffer P S h η I₀) (o : D.slab.Oriented)

private theorem eventually_radius : ∀ᶠ i : ℕ in atTop, P.R ≤ radius i :=
  (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop _

private theorem envelope_rate {C a : ℝ} (hC : 0 ≤ C) (i : ℕ) :
    C * radius i ^ a * enlargedEnvelope η D.e i ≤ C * (P.par.K + 1) * ((2:ℝ)^i)^a := by
  have h := mul_le_mul_of_nonneg_left (D.envelope_le i)
    (mul_nonneg hC (Real.rpow_nonneg (Exterior.radius_pos i).le a))
  exact h.trans_eq (by rw [radius]; ring)

/-- The all-order bounds of a prepared buffer give the exterior expansions. -/
theorem exterior : (geometry D.toBufferSlab o).Exterior := by
  obtain ⟨C,Cg,Cu,-,hg,hu,hJ⟩ := Buffer.PreparedBuffer.exterior_input P
  have H := hJ D
  constructor
  · refine fun j => ⟨Cg j * (P.par.K + 1),
      (eventually_radius (P := P)).mono fun i hi t ht x h₁ h₂ => ?_⟩
    have hs : ContDiff ℝ ∞ fun y => D.slab.slice (t,y) :=
      contDiffOn_univ.mp ((geometry D.toBufferSlab o).slice_contDiffOn.comp
        (contDiff_const.prodMk contDiff_id).contDiffOn fun y _ => ⟨ht,mem_univ y⟩)
    have hk : ContDiff ℝ ∞ fun y => D.slab.k (t,y) :=
      contDiffOn_univ.mp ((geometry D.toBufferSlab o).second_contDiffOn.comp
        (contDiff_const.prodMk contDiff_id).contDiffOn fun y _ => ⟨ht,mem_univ y⟩)
    have h₃ : (fun y => coefMatrix (D.slab.slice (t,y) - innerForm Space)) =
        fun y => coefMatrix (D.slab.slice (t,y)) - 1 := funext fun y => coef_sub_inner _
    have h₄ := iterated_form_le (r := j) (hs.sub (contDiff_const (c := innerForm Space))) x
    rw [h₃] at h₄
    have h₅ := mul_le_mul_of_nonneg_left (iterated_form_le (r := j) hk x)
      (show (0:ℝ) ≤ 2^i by positivity)
    exact (add_le_add h₄ h₅).trans ((H.metric_orders j i hi t ht x ⟨h₁,h₂⟩).trans
      (envelope_rate D (hg j).le i))
  · intro γ l
    obtain ⟨I,hI⟩ := exists_string γ
    refine ⟨Cu (degree γ) l * (P.par.K + 1),
      (eventually_radius (P := P)).mono fun i hi t ht x h₁ h₂ θ b => ?_⟩
    have h := H.phase_orders (degree γ) l i hi t ht x ⟨h₁,h₂⟩ θ b
    refine le_trans ?_ (h.trans (envelope_rate D (hu _ l).le i))
    have hF : ContDiffOn ℝ ∞ (Initial.Cap.Outer.lift (Exterior.Phase.rho D.flat t))
        (univ ×ˢ ({0} : Set Space)ᶜ) :=
      Exterior.RoundJets.lift_smooth (Exterior.Phase.smooth_rho D.flat ht).contMDiffOn
    have hs : IsOpen ((univ : Set Space) ×ˢ ({0} : Set Space)ᶜ) :=
      isOpen_univ.prod isClosed_singleton.isOpen_compl
    have hj : ContDiffOn ℝ ∞ (fun y => joint (Exterior.Phase.rho D.flat t) l (y,θ.val)) univ :=
      (Exterior.RoundJets.joint_smooth hs hF l).comp (contDiffOn_id.prodMk contDiffOn_const)
        fun _ _ => ⟨mem_univ _,ne_zero_of_mem_unit_sphere θ⟩
    have h₃ := Buffer.ordered_partial isOpen_univ hj (mem_univ x) I
    rw [hI] at h₃
    have h₄ : mixed ((geometry D.toBufferSlab o).error t) γ l x θ =
        iteratedFDeriv ℝ (degree γ) (fun y => joint (Exterior.Phase.rho D.flat t) l (y,θ.val)) x
          fun a => axis (I a) := h₃.symm
    rw [h₄]
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun I : Fin (degree γ) → Fin 3 => Exterior.RoundJets.length b
      (iteratedFDeriv ℝ (degree γ) (fun y => joint (Exterior.Phase.rho D.flat t) l (y,θ.val)) x
        fun a => axis (I a)) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ I)

end Prepared

end Curvature.Optical.MassiveShear.Prefix
