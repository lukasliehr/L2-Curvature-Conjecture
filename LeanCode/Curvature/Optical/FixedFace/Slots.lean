import Curvature.Optical.PlaneEnergy.First
import Curvature.Optical.PlaneEnergy.Slots

/-!
# Slot formulas for the connection and the norms on the sections

Used by `st:fm109-2:fixed-face-data` and `st:fd109-1:energy-projections`. The combined connection
of a plane energy satisfies the product rule on moving section vectors in every direction of the
face. Lengths are square sums over any orthonormal basis of the section metric.
-/

open Filter Module Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.FixedFace

open PlaneEnergy (form form_basis form_smul)
open Planar (Base strip)
open Sharp (X)
open Sharp.Frame (SlabField Smooth basis)
open Sharp.Frame.Spatial (array directional)
open Tensor (components covariantEquiv covar frameMatrix)

variable {K s : ℝ} (H : PlaneEnergy K s) {r : ℕ} {z : Base}

/-! ## Tensors with given values -/

/-- A function as a tensor field of rank zero. -/
def scalar (f : Base → ℝ) : SlabField 0 0 := fun z => (Tensor.scalarEquiv X).symm (f z)

/-- A field of covectors as a tensor field. -/
def covector (f : Base → X →L[ℝ] ℝ) : SlabField 0 1 := fun z =>
  (covariantEquiv X 1).symm (MultilinearMap.ofSubsingleton ℝ X ℝ 0 (f z).toLinearMap)

/-- A field of bilinear forms as a tensor field. -/
def bilinear (f : Base → Chart.Form X) : SlabField 0 2 := fun z =>
  Tensor.ofBilinear (f z).toBilinForm

theorem form_scalar (f : Base → ℝ) (w : Fin 0 → X) : form (scalar f z) w = f z := by
  change covariantEquiv X 0 _ w = _
  rw [Tensor.covariant_apply _ Fin.elim0,← Tensor.scalarEquiv_apply,scalar,
    LinearEquiv.apply_symm_apply]

theorem form_covector (f : Base → X →L[ℝ] ℝ) (w : Fin 1 → X) :
    form (covector f z) w = f z (w 0) := by
  change covariantEquiv X 1 ((covariantEquiv X 1).symm _) w = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem form_bilinear (f : Base → Chart.Form X) (w : Fin 2 → X) :
    form (bilinear f z) w = f z (w 0) (w 1) := by
  change covariantEquiv X 2 _ w = _
  rw [Tensor.covariant_apply _ Fin.elim0,bilinear,Tensor.ofBilinear_apply]
  rfl

theorem form_ext {U W : Tensor X 0 r} (h : ∀ w, form U w = form W w) : U = W :=
  (covariantEquiv X r).injective (MultilinearMap.ext h)

theorem form_add (U W : Tensor X 0 r) (w : Fin r → X) : form (U+W) w = form U w + form W w := by
  change covariantEquiv X r (U+W) w = _
  rw [map_add]
  rfl

theorem form_insert (U : Tensor X 0 (r+1)) (v : X) (w : Fin r → X) :
    form (Tensor.insert 0 v U) w = form U (Fin.cons v w) := by
  change covariantEquiv X r _ w = covariantEquiv X (r+1) _ _
  rw [Tensor.covariant_apply _ Fin.elim0,Tensor.covariant_apply _ Fin.elim0]
  induction U using Tensor.induction (finBasis ℝ X) with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | smul t a ha => simp only [map_smul,ha]
  | elem u a => simp [Tensor.insert_elementary,Fin.prod_univ_succ]

/-! ## Smoothness -/

theorem smooth_iff {F : SlabField 0 r} :
    Smooth s F ↔ ∀ w, ContDiffOn ℝ ∞ (fun z => form (F z) (basis ∘ w)) (strip s) := by
  constructor
  · intro h w
    exact (h Fin.elim0 w).congr fun z _ => form_basis (F z) Fin.elim0 w
  · intro h I w
    rw [Subsingleton.elim I Fin.elim0]
    exact (h w).congr fun z _ => (form_basis (F z) Fin.elim0 w).symm

theorem scalar_smooth {f : Base → ℝ} (hf : ContDiffOn ℝ ∞ f (strip s)) : Smooth s (scalar f) :=
  smooth_iff.mpr fun _ => hf.congr fun _ _ => form_scalar f _

theorem covector_smooth {f : Base → X →L[ℝ] ℝ} (hf : ContDiffOn ℝ ∞ f (strip s)) :
    Smooth s (covector f) :=
  smooth_iff.mpr fun _ => (hf.clm_apply contDiffOn_const).congr fun _ _ => form_covector f _

theorem bilinear_smooth {f : Base → Chart.Form X} (hf : ContDiffOn ℝ ∞ f (strip s)) :
    Smooth s (bilinear f) :=
  smooth_iff.mpr fun _ => ((hf.clm_apply contDiffOn_const).clm_apply contDiffOn_const).congr
    fun _ _ => form_bilinear f _

/-! ## The connection in every direction -/

/-- The connection form of the section connection in the direction `V`. -/
def shift (z V : Base) : X →L[ℝ] X :=
  V.1 • H.A z + Chart.christoffel (H.P z.1).g z.2 V.2

/-- The derivative of a moving section vector in the direction `V`. -/
def vectorCov (Y : Base → X) (z V : Base) : X :=
  fderivWithin ℝ Y (strip s) z V + shift H z V (Y z)

include H in
theorem strip_unique : UniqueDiffOn ℝ (strip s) :=
  (uniqueDiffOn_Icc H.time.1).prod uniqueDiffOn_univ

private theorem slot (U : Tensor X 0 r) (w : Fin r → Fin 2) (i : Fin r) (v : X) :
    form U (Function.update (basis ∘ w) i v) =
      ∑ j, basis.dualBasis j v * components basis 0 r U (Fin.elim0,Function.update w i j) := by
  rw [← ContinuousMultilinearMap.toContinuousLinearMap_apply]
  conv_lhs => rw [← basis.sum_repr v]
  simp only [map_sum,map_smul,smul_eq_mul,Basis.dualBasis_apply,
    ContinuousMultilinearMap.toContinuousLinearMap_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← form_basis U Fin.elim0,Function.comp_update]

variable {H} in
theorem cov_basis {F : SlabField 0 r} (hf : Smooth s F) (hz : z ∈ strip s) (V : Base)
    (w : Fin r → Fin 2) : form (H.cov F V z) (basis ∘ w) =
      fderivWithin ℝ (fun y => form (F y) (basis ∘ w)) (strip s) z V -
        ∑ i, form (F z) (Function.update (basis ∘ w) i (shift H z V (basis (w i)))) := by
  have hd := (smooth_iff.mp hf w).differentiableOn (by simp) z hz
  have ht : derivWithin (fun q => form (F (q,z.2)) (basis ∘ w)) (Icc 0 s) z.1 =
      fderivWithin ℝ (fun y => form (F y) (basis ∘ w)) (strip s) z (1,0) :=
    (ClosedData.time_derivative hd).derivWithin (uniqueDiffOn_Icc H.time.1 _ hz.1)
  have hx : fderiv ℝ (fun x => form (F (z.1,x)) (basis ∘ w)) z.2 V.2 =
      fderivWithin ℝ (fun y => form (F y) (basis ∘ w)) (strip s) z (0,V.2) := by
    have hm : MapsTo (fun x => ((z.1,x) : Base)) univ (strip s) := fun x _ => ⟨hz.1,mem_univ _⟩
    have h := hd.hasFDerivWithinAt.comp (s := univ) z.2
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2).hasFDerivWithinAt hm
    rw [hasFDerivWithinAt_univ] at h
    exact DFunLike.congr_fun h.fderiv V.2
  have hs : form (Tensor.insert 0 V.2 (H.gradient F z)) (basis ∘ w) =
      fderiv ℝ (fun x => form (F (z.1,x)) (basis ∘ w)) z.2 V.2 -
        ∑ i, form (F z) (Function.update (basis ∘ w) i
          (Chart.christoffel (H.P z.1).g z.2 V.2 (basis (w i)))) := by
    have h := Sharp.Frame.Spatial.spatial_array (H.P z.1) (fun y => F (z.1,y)) z.2 V.2
    rw [← Sharp.Frame.spatial_insert] at h
    have h' := congrFun (congrFun h Fin.elim0) w
    rw [form_basis _ Fin.elim0]
    refine h'.trans ?_
    simp only [slot,form_basis _ Fin.elim0,Tensor.covar_apply,Finset.univ_eq_empty (α := Fin 0),
      Finset.sum_empty,add_zero,Sharp.Frame.Spatial.gamma,Tensor.frameMatrix_apply,array,
      directional,Matrix.of_apply]
  have hV : V = V.1 • ((1,0) : Base) + (0,V.2) := by ext1 <;> simp
  have hc : H.cov F V z = V.1 • H.Dt F z + Tensor.insert 0 V.2 (H.gradient F z) := rfl
  rw [hc,form_add,form_smul,hs,hx,PlaneEnergy.Dt,PlaneEnergy.dt_basis,ht]
  conv_rhs => rw [hV,map_add,map_smul]
  simp only [shift,add_apply,smul_apply,ContinuousMultilinearMap.map_update_add,
    ContinuousMultilinearMap.map_update_smul,Finset.sum_add_distrib,smul_eq_mul,← Finset.mul_sum,
    Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,mul_one,add_zero,zero_add,smul_zero]
  ring

private def read (r : ℕ) : ((Fin r → Fin 2) → ℝ) →L[ℝ] (X [×r]→L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap {
    toFun a := form ((components basis 0 r).symm fun w => a w.2)
    map_add' a b := by
      refine ContinuousMultilinearMap.ext fun v => ?_
      rw [add_apply,← form_add,← map_add]
      rfl
    map_smul' c a := by
      refine ContinuousMultilinearMap.ext fun v => ?_
      rw [RingHom.id_apply,smul_apply,smul_eq_mul,← form_smul,← map_smul]
      rfl }

private theorem read_basis (a : (Fin r → Fin 2) → ℝ) (w : Fin r → Fin 2) :
    read r a (basis ∘ w) = a w := by
  change form ((components basis 0 r).symm _) (basis ∘ w) = _
  rw [form_basis _ Fin.elim0,LinearEquiv.apply_symm_apply]

private theorem multi_ext {f g : X [×r]→L[ℝ] ℝ} (h : ∀ w : Fin r → Fin 2,
    f (basis ∘ w) = g (basis ∘ w)) : f = g :=
  ContinuousMultilinearMap.ext fun v => DFunLike.congr_fun
    (Basis.ext_multilinear (fun _ : Fin r => basis) (f := f.toMultilinearMap)
      (g := g.toMultilinearMap) h) v

variable {H} in
/-- The product rule on moving section vectors, in every direction of the face. -/
theorem cov_form {F : SlabField 0 r} (hf : Smooth s F) (hz : z ∈ strip s) (V : Base)
    {Y : Fin r → Base → X} (hy : ∀ i, DifferentiableWithinAt ℝ (Y i) (strip s) z) :
    form (H.cov F V z) (fun i => Y i z) =
      fderivWithin ℝ (fun y => form (F y) (fun i => Y i y)) (strip s) z V -
        ∑ i, form (F z) (Function.update (fun j => Y j z) i (vectorCov H (Y i) z V)) := by
  have hd := hasFDerivWithinAt_pi.mpr fun w =>
    ((smooth_iff.mp hf w).differentiableOn (by simp) z hz).hasFDerivWithinAt
  have hr := (read r).hasFDerivAt.comp_hasFDerivWithinAt z hd
  have he : (read r) ∘ (fun y w => form (F y) (basis ∘ w)) = fun y => form (F y) :=
    funext fun y => multi_ext fun w => read_basis _ w
  rw [he] at hr
  have h := (hr.continuousMultilinearMap_apply fun i => (hy i).hasFDerivWithinAt).fderivWithin
    (strip_unique H z hz)
  have hV : (read r).comp (ContinuousLinearMap.pi fun w =>
      fderivWithin ℝ (fun y => form (F y) (basis ∘ w)) (strip s) z) V =
      form (H.cov F V z) + Chart.slotAction (E := X) r (shift H z V) (form (F z)) := by
    refine multi_ext fun w => ?_
    refine (read_basis _ w).trans ?_
    rw [add_apply,cov_basis hf hz,Chart.slotAction_apply]
    exact (sub_add_cancel _ _).symm
  have hV' : form (H.cov F V z) (fun i => Y i z) = (read r).comp (ContinuousLinearMap.pi fun w =>
      fderivWithin ℝ (fun y => form (F y) (basis ∘ w)) (strip s) z) V (fun i => Y i z) -
      Chart.slotAction (E := X) r (shift H z V) (form (F z)) (fun i => Y i z) := by
    rw [hV,add_apply,add_sub_cancel_right]
  rw [h,hV',Chart.slotAction_apply]
  simp only [add_apply,sum_apply,ContinuousLinearMap.comp_apply,vectorCov,
    ContinuousMultilinearMap.toContinuousLinearMap_apply,ContinuousMultilinearMap.apply_apply,
    ContinuousMultilinearMap.map_update_add,Finset.sum_add_distrib]
  ring

variable {H} in
/-- The derivative in the direction of the generator. -/
theorem DL_cov (F : SlabField 0 r) (z : Base) :
    H.DL F z = H.cov F ((H.n z)⁻¹,0) z := by
  change _ = (H.n z)⁻¹ • H.Dt F z + Tensor.insert 0 (0:X) (H.gradient F z)
  have h : Tensor.insert 0 (0:X) (H.gradient F z) = 0 := form_ext fun w => by
    have hw := (form (H.gradient F z)).map_coord_zero (m := Fin.cons 0 w) 0 rfl
    have h0 := form_smul 0 (0 : Tensor X 0 r) w
    rw [form_insert,hw]
    rw [zero_smul,zero_mul] at h0
    exact h0.symm
  rw [h,add_zero]
  rfl

theorem gradient_cov (F : SlabField 0 r) (z : Base) (v : X) :
    Tensor.insert 0 v (H.gradient F z) = H.cov F (0,v) z := by
  change _ = (0:ℝ) • H.Dt F z + _
  rw [zero_smul,zero_add]

/-! ## Square sums over orthonormal bases -/

variable {H} in
theorem length_basis (U : Tensor X 0 r) {b : Fin 2 → X}
    (hb : ∀ i j, (H.P z.1).g z.2 (b i) (b j) = if i = j then 1 else 0) :
    Tensor.metricNorm (H.flat z) U ^ 2 = ∑ w : Fin r → Fin 2, form U (b ∘ w) ^ 2 := by
  have hl : LinearIndependent ℝ b := by
    refine linearIndependent_iff'.mpr fun S c hc i hi => ?_
    have h := congrArg (fun y => (H.P z.1).g z.2 (b i) y) hc
    simpa [hb,hi] using h
  let B : Module.Basis (Fin 2) ℝ X := basisOfLinearIndependentOfCardEqFinrank hl (by simp [X])
  have hB (i : Fin 2) : B i = b i := by simp [B]
  have ho (i j : Fin 2) : H.flat z (B i) (B j) = if i = j then 1 else 0 := by
    rw [hB,hB]
    exact hb i j
  rw [Tensor.metricNorm_ortho ho,EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type,
    Fintype.sum_unique]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [PiLp.toLp_apply,Tensor.components_eq_evaluate,← Tensor.covariant_apply]
  exact congrArg (fun v => form U v ^ 2) (funext fun i => hB _)

variable {H} in
theorem length_gradient (F : SlabField 0 r) {b : Fin 2 → X}
    (hb : ∀ i j, (H.P z.1).g z.2 (b i) (b j) = if i = j then 1 else 0) :
    H.length (H.gradient F) z ^ 2 =
      ∑ i, Tensor.metricNorm (H.flat z) (H.cov F (0,b i) z) ^ 2 := by
  rw [PlaneEnergy.length,length_basis _ hb,← (Fin.consEquiv fun _ => Fin 2).sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [length_basis _ hb]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← gradient_cov,form_insert]
  exact congrArg (fun v => form (H.gradient F z) v ^ 2)
    (funext fun j => Fin.cases rfl (fun _ => rfl) j)

end Curvature.Optical.FixedFace
