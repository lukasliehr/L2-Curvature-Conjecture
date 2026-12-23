import Curvature.Optical.FixedFace.Cap.Geometry

/-!
# The derivative of the cylinder in the bundle of cylinder forms

Definition `st:fd109-1:cap-spaces`, the bundle `T^*H ⊗ E`. The gradient in this bundle consists of
the derivatives `(D_{e_a}U)(f_i)` of the cylinder for every smooth form U with values in the slice.
For the identification `𝓘` the components are constant and `D𝓘 = 𝒬`, so the connections of
`T^*H ⊗ E` and of the restricted slice tensors of rank two differ by the entries of `𝒬`.
-/

open Filter Function Module Set Manifold IsManifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

/-- The derivative of the identification is `𝒬`. -/
theorem Curvature.Optical.Cylinder.Data.D_identify {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
    [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t u : M → ℝ} {s u₀ : ℝ} (A : Curvature.Optical.Cylinder.Data I g t u s u₀)
    (z Y Y' : Curvature.Optical.Cylinder.Base) : A.D A.identifyL z Y Y' = A.Q z Y Y' := rfl

/-- The square sum of the entries of `𝒬` along the section directions. -/
theorem Curvature.Optical.Cylinder.Data.Q_entries {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
    [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t u : M → ℝ} {s u₀ : ℝ} (A : Curvature.Optical.Cylinder.Data I g t u s u₀)
    {z : Curvature.Optical.Cylinder.Base} (hz : z ∈ Curvature.Optical.Cylinder.domain s)
    (a : Fin 2) :
    ∑ i, ∑ j, g (A.Φ z) (A.Q z (0,A.axes z a) (A.frame z i)) (A.spatialFrame j z) ^ 2 ≤
      2 * ‖A.kEntries z‖ ^ 2 := by
  have hT (Y Y' : Curvature.Optical.Cylinder.Base) :
      g (A.Φ z) (A.T (A.Φ z)) (A.Q z Y Y') = 0 := by
    rw [Curvature.Optical.Cylinder.Data.Q,map_sub,A.nablaE_spatial,A.identify_spatial hz,sub_zero]
  have hn (Y : TangentSpace I (A.Φ z)) (hY : g (A.Φ z) (A.T (A.Φ z)) Y = 0) :
      0 ≤ A.lengthSq z Y := by
    rw [A.square_sum hz hY]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs : ∑ i, ∑ j, g (A.Φ z) (A.Q z (0,A.axes z a) (A.frame z i)) (A.spatialFrame j z) ^ 2 =
      ∑ i, A.lengthSq z (A.Q z (A.frame z a.succ) (A.frame z i)) :=
    Finset.sum_congr rfl fun i _ => (A.square_sum hz (hT _ _)).symm
  have hl : ∑ i, A.lengthSq z (A.Q z (A.frame z a.succ) (A.frame z i)) ≤ A.square A.Q z :=
    Finset.single_le_sum (f := fun k => ∑ i, A.lengthSq z (A.Q z (A.frame z k) (A.frame z i)))
      (fun k _ => Finset.sum_nonneg fun i _ => hn _ (hT _ _)) (Finset.mem_univ a.succ)
  have hq : 0 ≤ A.square A.Q z :=
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun i _ => hn _ (hT _ _)
  have hb := pow_le_pow_left₀ (Real.sqrt_nonneg _) (A.Q_bound hz) 2
  rw [Real.sq_sqrt hq,mul_pow,Real.sq_sqrt zero_le_two] at hb
  exact hs.trans_le (hl.trans hb)

namespace Curvature.Optical.FixedFace

/-- A matrix in the first slot. -/
private theorem twist_length {κ : Type*} [Fintype κ] [DecidableEq κ] {A : κ → κ → ℝ} {b : ℝ}
    (hA : ∑ i, ∑ j, A i j ^ 2 ≤ 2 * b ^ 2) (hb : 0 ≤ b) (w : EuclideanSpace ℝ (Fin 2 → κ)) :
    ‖(WithLp.toLp 2 fun I => ∑ j, A (I 0) j * w (update I 0 j) :
      EuclideanSpace ℝ (Fin 2 → κ))‖ ≤ √2 * b * ‖w‖ := by
  have hw : ∑ i, ∑ j, w ![j,i] ^ 2 = ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq,← (finTwoArrowEquiv κ).symm.sum_comp,Fintype.sum_prod_type,
      Finset.sum_comm]
    simp only [Real.norm_eq_abs,sq_abs]
    rfl
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [EuclideanSpace.norm_sq_eq,← (finTwoArrowEquiv κ).symm.sum_comp,Fintype.sum_prod_type]
  have h (i i' : κ) : ‖∑ j, A i j * w (update ![i,i'] 0 j)‖ ^ 2 ≤
      (∑ j, A i j ^ 2) * ∑ j, w ![j,i'] ^ 2 := by
    have hu (j : κ) : update ![i,i'] 0 j = ![j,i'] := by
      funext k
      fin_cases k <;> simp
    simp only [hu,Real.norm_eq_abs,sq_abs]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun i' _ => h i i').trans ?_
  simp only [← Finset.mul_sum]
  rw [hw,← Finset.sum_mul,mul_pow,mul_pow,Real.sq_sqrt zero_le_two]
  exact mul_le_mul_of_nonneg_right hA (sq_nonneg _)

namespace Moving

variable {κ E F : Type*} [Fintype κ] [DecidableEq κ] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] (M : Moving E κ) (N : Moving F κ)

/-- The derivative of a field of linear maps on a fixed vector. -/
theorem mapDeriv_const {T : Heat.Plane.X → E →L[ℝ] F} (hT : ContDiff ℝ ∞ T) (x Y : Heat.Plane.X)
    (w : E) :
    Projection.mapDeriv N.form M.form univ T x Y w =
      Projection.vec N.form univ (fun y => T y w) x Y - T x (M.form x Y w) := by
  have hd : fderivWithin ℝ (fun y => T y w) univ x Y = fderivWithin ℝ T univ x Y w := by
    rw [fderivWithin_univ,fderivWithin_univ]
    exact DFunLike.congr_fun (((ContinuousLinearMap.apply ℝ F w).hasFDerivAt.comp x
      (hT.differentiable (by simp) x).hasFDerivAt).fderiv) Y
  rw [Projection.vec,hd]
  rfl

variable {K : ℝ} (P : Heat.Plane.Comparable K) (e : Fin 2 → Heat.Plane.X → Heat.Plane.X)
  (he : ∀ a, ContDiff ℝ ∞ (e a)) (ho : ∀ x a b, P.g x (e a x) (e b x) = if a = b then 1 else 0)

/-- The gradients of the same components as a map between two bundles and as a tensor of rank two
on the second bundle. -/
theorem maps_difference (G : Heat.Plane.X → EuclideanSpace ℝ (Fin 2 → κ)) (x : Heat.Plane.X)
    (a : Fin 2) (I : Fin 2 → κ) : (M.maps N P e he ho).gradient G x a I =
      (N.covariant P e he ho 2).gradient G x a I +
        ∑ j, (N.omega (e a) (I 0) j x - M.omega (e a) (I 0) j x) * G x (update I 0 j) := by
  rw [CapBundle.gradient_apply,CapBundle.gradient_apply,PiLp.add_apply,PiLp.add_apply]
  change fderiv ℝ G x (e a x) I + Slot.action _ (G x) I =
    fderiv ℝ G x (e a x) I + Slot.action _ (G x) I + _
  rw [Slot.action_apply,Slot.action_apply,Fin.sum_univ_two,Fin.sum_univ_two]
  simp only [sub_mul,Finset.sum_sub_distrib,Matrix.cons_val_zero,Matrix.cons_val_one]
  ring

/-- The gradient of the constant identity matrix. -/
theorem maps_identity (x : Heat.Plane.X) (a : Fin 2) (i j : κ) :
    (M.maps N P e he ho).gradient (fun _ => WithLp.toLp 2 fun I : Fin 2 → κ =>
      if I 0 = I 1 then (1:ℝ) else 0) x a ![i,j] =
        N.omega (e a) i j x - M.omega (e a) i j x := by
  rw [CapBundle.gradient_apply,fderiv_const_apply,zero_apply,zero_add]
  change Slot.action _ _ ![i,j] = _
  rw [Slot.action_apply,Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,update_self,ne_eq,one_ne_zero,
    not_false_eq_true,zero_ne_one,update_of_ne,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [N.omega_skew (e a) j i x]
  ring

end Moving

namespace Charts

open Bel (ChartPoint ChartSpace)
open Chart (Form)
open Cylinder (Base domain)
open DivCurl (arrayNorm)
open Heat.Plane (X)
open NormalizedPhase.Interval
open Projection

attribute [local instance] Time.Domain.charts Time.Domain.manifold

variable {S Λ η K : ℝ} {B : Lapse.Data S Λ η} (C : Charts B K) (v : ℝ) {s : ℝ}
  (hs : s ∈ Ioc 0 S) {t : ℝ} (ht : t ∈ Icc 0 s)

local notation "𝓐" => C.cylinder v hs
local notation "D" => domain s

/-- The values of a cylinder form as slice vectors in the chart. -/
def formMap (U : (𝓐).OneForm) (z : Base) : Base →L[ℝ] ChartSpace :=
  (ContinuousLinearMap.snd ℝ ℝ ChartSpace).comp ((dι (C.face v z)).comp (U z))

/-- A form with values in the slice has no time component. -/
theorem formMap_link {U : (𝓐).OneForm} (hU : (𝓐).IsSpatialForm U) {z : Base} (hz : z ∈ D)
    (Y : Base) : dι (C.face v z) (U z Y) = (0,C.formMap v hs U z Y) := by
  have h : metric B (C.face v z) (normal model (metric B) (clock B) (C.face v z)) (U z Y) = 0 :=
    hU Y z hz
  rw [metric_apply,normal_eq,Charts.T_pair] at h
  refine Prod.ext ?_ rfl
  exact (mul_eq_zero.mp (neg_eq_zero.mp h)).resolve_left (B.n_pos (mem_slab _)).ne'

/-- The coordinates of `(D_YU)(Y')`. -/
theorem derivative_link {U : (𝓐).OneForm} (hU : (𝓐).IsSpatialForm U)
    (hf : ContDiffOn ℝ ∞ (C.formMap v hs U) D) {z : Base} (hz : z ∈ D) (Y Y' : Base) :
    dι (C.face v z) ((𝓐).D U z Y Y') = (0,
      vec (slice B.toFramed (C.faceIn v) D) D (fun y => C.formMap v hs U y Y') z Y -
        C.formMap v hs U z ((𝓐).Γ z Y Y')) := by
  have hd : DifferentiableWithinAt ℝ (fun y => C.formMap v hs U y Y') D z :=
    ((hf z hz).differentiableWithinAt (by simp)).clm_apply (differentiableWithinAt_const _)
  have h₁ := C.nablaE_link v hs hz hd (F := fun y => U y Y')
    (fun y hy => C.formMap_link v hs hU hy Y') Y
  refine (map_sub (dι (C.face v z)) _ _).trans ?_
  refine (congrArg₂ (· - ·) h₁ (C.formMap_link v hs hU hz _)).trans ?_
  exact Prod.ext (sub_zero _) rfl

/-- The derivative of the coordinates of a form along the cut. -/
theorem form_mapDeriv {U : (𝓐).OneForm} (hf : ContDiffOn ℝ ∞ (C.formMap v hs U) D) (x e : X)
    (Y : Base) : mapDeriv (C.sliceFrame v hs ht).form (C.ambientFrame v hs ht).form univ
        (fun y => C.formMap v hs U (t,y)) x e Y =
      vec (slice B.toFramed (C.faceIn v) D) D (fun y => C.formMap v hs U y Y) (t,x) (0,e) -
        C.formMap v hs U (t,x) ((𝓐).Γ (t,x) (0,e) Y) := by
  have hz := cut_mem ht x
  have hT : ContDiff ℝ ∞ fun y : X => C.formMap v hs U (t,y) := cut_smooth ht hf
  have hd : DifferentiableWithinAt ℝ (fun y => C.formMap v hs U y Y) D (t,x) :=
    ((hf _ hz).differentiableWithinAt (by simp)).clm_apply (differentiableWithinAt_const _)
  rw [(C.ambientFrame v hs ht).mapDeriv_const (C.sliceFrame v hs ht) hT x e Y]
  exact congrArg (· - C.formMap v hs U (t,x) ((𝓐).Γ (t,x) (0,e) Y)) (C.cut_vec v hs ht hd e)

/-- The entries of the derivative D in the slice metric of the chart. -/
theorem derivative_entry {U : (𝓐).OneForm} (hU : (𝓐).IsSpatialForm U)
    (hf : ContDiffOn ℝ ∞ (C.formMap v hs U) D) (x e : X) (Y : Base) (i : Fin 3) :
    B.g (C.faceIn v (t,x)) (mapDeriv (C.sliceFrame v hs ht).form (C.ambientFrame v hs ht).form univ
        (fun y => C.formMap v hs U (t,y)) x e Y) (C.screenTriple v hs (t,x) i) =
      metric B (C.face v (t,x)) ((𝓐).D U (t,x) (0,e) Y) ((𝓐).spatialFrame i (t,x)) := by
  have hz := cut_mem ht x
  rw [C.form_mapDeriv v hs ht hf]
  exact (C.link_metric v hs hz (C.derivative_link v hs hU hf hz _ _)
    (C.spatialFrame_link v hs hz _)).symm

set_option maxRecDepth 4000 in
/-- The gradient of a cylinder form consists of the derivatives D of the cylinder along the cut. -/
theorem form_gradient {U : (𝓐).OneForm} (hU : (𝓐).IsSpatialForm U)
    (hf : ContDiffOn ℝ ∞ (C.formMap v hs U) D) (x : X) (a : Fin 2) (I : Fin 2 → Fin 3) :
    (C.cylinderForms v hs ht).gradient ((C.ambientFrame v hs ht).mapEntries
        (C.sliceFrame v hs ht) fun y => C.formMap v hs U (t,y)) x a I =
      metric B (C.face v (t,x)) ((𝓐).D U (t,x) (0,(𝓐).axes (t,x) a) ((𝓐).frame (t,x) (I 0)))
        ((𝓐).spatialFrame (I 1) (t,x)) := by
  have hT : ContDiff ℝ ∞ fun y : X => C.formMap v hs U (t,y) := cut_smooth ht hf
  refine ((C.ambientFrame v hs ht).maps_gradient (C.sliceFrame v hs ht) _ _ _ _ hT x a I).trans ?_
  exact C.derivative_entry v hs ht hU hf x _ _ _

/-! ## The identification -/

theorem identify_map {z : Base} (hz : z ∈ D) : C.formMap v hs (𝓐).identifyL z =
    (B.n (C.faceIn v z) • ContinuousLinearMap.fst ℝ ℝ X).smulRight (V B C.U (C.faceIn v z)) +
      (slope C v z).comp (ContinuousLinearMap.snd ℝ ℝ X) := by
  refine ContinuousLinearMap.ext fun Y => ?_
  have h : dι (C.face v z) ((𝓐).identifyL z Y) =
      (B.n (C.faceIn v z) * Y.1) • ((0:ℝ),V B C.U (C.faceIn v z)) + (0,slope C v z Y.2) := by
    refine (map_add (dι (C.face v z)) _ _).trans (congrArg₂ (· + ·) ?_ (C.lift_face v hs hz _))
    refine (map_smul (dι (C.face v z)) _ _).trans (congrArg₂ (· • ·) ?_ (C.normal_face v hs hz))
    exact congrArg (· * Y.1) (C.cylinder_n v hs hz)
  exact congrArg Prod.snd h

theorem identify_smooth : ContDiffOn ℝ ∞ (C.formMap v hs (𝓐).identifyL) D := by
  have hf := C.faceIn_on v hs
  have hm := C.faceIn_maps v hs
  have hn : ContDiffOn ℝ ∞ (fun z => B.n (C.faceIn v z)) D := B.lapse_smooth.comp hf hm
  have hV : ContDiffOn ℝ ∞ (fun z => V B C.U (C.faceIn v z)) D := C.V_smooth.smooth.comp hf hm
  refine ContDiffOn.congr ?_ fun z hz => C.identify_map v hs hz
  exact ((hn.smul contDiffOn_const).smulRight hV).add
    ((slope_smooth C v hs).clm_comp contDiffOn_const)

/-- The entries of the identification are constant. -/
theorem identify_entries (x : X) (I : Fin 2 → Fin 3) : (C.ambientFrame v hs ht).mapEntries
    (C.sliceFrame v hs ht) (fun y => C.formMap v hs (𝓐).identifyL (t,y)) x I =
      if I 0 = I 1 then 1 else 0 := by
  have hz := cut_mem ht x
  have h : C.formMap v hs (𝓐).identifyL (t,x) ((𝓐).frame (t,x) (I 0)) =
      C.screenTriple v hs (t,x) (I 0) := congrArg Prod.snd (C.spatialFrame_link v hs hz (I 0))
  refine (congrArg (fun y => B.g (C.faceIn v (t,x)) y (C.screenTriple v hs (t,x) (I 1))) h).trans ?_
  exact C.screenTriple_ortho v hs hz _ _

/-! ## The difference of the two connections -/

/-- The entries `⟨𝒬(e_a,f_i),w_j⟩` in the frames `f = (L,e₁,e₂)` and `w = (V,e₁,e₂)`. -/
def twist (a : Fin 2) (i j : Fin 3) (z : Base) : ℝ :=
  metric B (C.face v z) ((𝓐).Q z (0,(𝓐).axes z a) ((𝓐).frame z i)) ((𝓐).spatialFrame j z)

set_option maxRecDepth 4000 in
/-- The connection matrices of the slice and of the cylinder differ by the entries of `𝒬`. -/
theorem omega_difference (x : X) (a : Fin 2) (i j : Fin 3) :
    (C.sliceFrame v hs ht).omega (fun y => (𝓐).axes (t,y) a) i j x -
      (C.ambientFrame v hs ht).omega (fun y => (𝓐).axes (t,y) a) i j x =
        C.twist v hs a i j (t,x) := by
  have h := C.form_gradient v hs ht (𝓐).identifyL_spatial (C.identify_smooth v hs) x a ![i,j]
  have hc : ((C.ambientFrame v hs ht).mapEntries (C.sliceFrame v hs ht) fun y =>
      C.formMap v hs (𝓐).identifyL (t,y)) = fun _ => WithLp.toLp 2 fun I : Fin 2 → Fin 3 =>
        if I 0 = I 1 then (1:ℝ) else 0 := funext fun y => PiLp.ext fun I =>
    C.identify_entries v hs ht y I
  rw [hc,(𝓐).D_identify] at h
  have h' := (C.ambientFrame v hs ht).maps_identity (C.sliceFrame v hs ht) (C.sections v hs t)
    (fun a x => (𝓐).axes (t,x) a) ((𝓐).axes_section ht) (C.section_ortho v hs ht) x a i j
  exact h'.symm.trans h

set_option maxRecDepth 4000 in
/-- The gradients of the same components in the two bundles. -/
theorem gradient_difference (F : X → EuclideanSpace ℝ (Fin 2 → Fin 3)) (x : X) (a : Fin 2)
    (I : Fin 2 → Fin 3) : (C.cylinderForms v hs ht).gradient F x a I =
      (C.restricted v hs ht 2).gradient F x a I +
        ∑ j, C.twist v hs a (I 0) j (t,x) * F x (update I 0 j) := by
  have h := (C.ambientFrame v hs ht).maps_difference (C.sliceFrame v hs ht) (C.sections v hs t)
    (fun a x => (𝓐).axes (t,x) a) ((𝓐).axes_section ht) (C.section_ortho v hs ht) F x a I
  simp only [C.omega_difference v hs ht] at h
  exact h

theorem twist_size {z : Base} (hz : z ∈ D) (a : Fin 2) :
    ∑ i, ∑ j, C.twist v hs a i j z ^ 2 ≤
      2 * Lapse.Framed.len (secondEntries B) (C.faceIn v z) ^ 2 := by
  rw [← C.entries_len v hs hz]
  exact (𝓐).Q_entries hz a

/-- The two gradients differ by at most `√2|k|` times the length. -/
theorem form_gradient_le (F : X → EuclideanSpace ℝ (Fin 2 → Fin 3)) (x : X) (a : Fin 2) :
    ‖(C.cylinderForms v hs ht).gradient F x a‖ ≤ ‖(C.restricted v hs ht 2).gradient F x a‖ +
      √2 * Lapse.Framed.len (secondEntries B) (C.faceIn v (t,x)) * ‖F x‖ := by
  have hz := cut_mem ht x
  let E : EuclideanSpace ℝ (Fin 2 → Fin 3) := WithLp.toLp 2 fun I =>
    ∑ j, C.twist v hs a (I 0) j (t,x) * F x (update I 0 j)
  have he : (C.cylinderForms v hs ht).gradient F x a =
      (C.restricted v hs ht 2).gradient F x a + E :=
    PiLp.ext fun I => C.gradient_difference v hs ht F x a I
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  exact twist_length (C.twist_size v hs hz a) (Lapse.Framed.len_nonneg _ _) (F x)

end Charts
end Curvature.Optical.FixedFace
