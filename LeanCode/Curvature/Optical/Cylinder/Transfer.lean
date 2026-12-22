import Curvature.Optical.Cylinder.Twisted

/-!
# Transferring a slice bilinear form to the cylinder

For `st:fd109-1:cylinder-form-transfer` raise the second slot of a
smooth form on the slice bundle and use the isometry in the first. The
derivative differs from the product derivative by the difference of the
two connections, whose square sum is controlled by the second form.
-/

open Filter Set Manifold IsManifold Module
open scoped ContDiff Topology Manifold
noncomputable section
namespace Curvature.Optical.Cylinder.Data
open Transported Coarea
open Sharp (X)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {t u : M → ℝ} {s u₀ : ℝ}
    (A : Data I g t u s u₀) {z : Base}

local notation "D" => domain s

set_option backward.isDefEq.respectTransparency false

/-- A bilinear form on the slice bundle. Only its values on slice vectors are used. -/
abbrev SliceForm := ∀ z : Base, TangentSpace I (A.Φ z) →L[ℝ] TangentSpace I (A.Φ z) →L[ℝ] ℝ

def formEntry (W : A.SliceForm) (i j : Fin 3) (z : Base) :=
  W z (A.spatialFrame i z) (A.spatialFrame j z)

/-- Smoothness in the smooth orthonormal frame, up to both caps. -/
def SmoothForm (W : A.SliceForm) : Prop := ∀ i j, ContDiffOn ℝ ∞ (A.formEntry W i j) D

/-- The derivative of $W(F,G)$ after removing the derivatives of both slots. -/
def slotDerivative (W : A.SliceForm) (F G : A.Section) (z V : Base) : ℝ :=
  fderivWithin ℝ (fun y => W y (F y) (G y)) D z V - W z (A.nablaE F z V) (G z) -
    W z (F z) (A.nablaE G z V)

/-- The product connection $\nabla_V^EW$ as a bilinear form. -/
def nablaForm (W : A.SliceForm) (z V : Base) :
    TangentSpace I (A.Φ z) →L[ℝ] TangentSpace I (A.Φ z) →L[ℝ] ℝ :=
  ∑ i, ∑ j, A.slotDerivative W (A.spatialFrame i) (A.spatialFrame j) z V •
    (g (A.Φ z) (A.spatialFrame i z)).smulRight (g (A.Φ z) (A.spatialFrame j z))

theorem nablaForm_apply (W : A.SliceForm) (z V : Base) (Y Z : TangentSpace I (A.Φ z)) :
    A.nablaForm W z V Y Z = ∑ i, ∑ j, g (A.Φ z) (A.spatialFrame i z) Y *
      g (A.Φ z) (A.spatialFrame j z) Z *
        A.slotDerivative W (A.spatialFrame i) (A.spatialFrame j) z V := by
  simp only [nablaForm,sum_apply,smul_apply,ContinuousLinearMap.smulRight_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

variable {A}

theorem expand (W : A.SliceForm) (hz : z ∈ D) {Y Z : TangentSpace I (A.Φ z)}
    (hY : g (A.Φ z) (A.T (A.Φ z)) Y = 0) (hZ : g (A.Φ z) (A.T (A.Φ z)) Z = 0) :
    W z Y Z = ∑ i, ∑ j, g (A.Φ z) (A.spatialFrame i z) Y * g (A.Φ z) (A.spatialFrame j z) Z *
      A.formEntry W i j z := by
  conv_lhs => rw [A.spatial_sum hz hY,A.spatial_sum hz hZ]
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [A.metric.symm _ Y,A.metric.symm _ Z,formEntry]
  ring

theorem Regular.nablaE_frame {F : A.Section} (hF : A.Regular F) (hs : A.IsSpatial F)
    (hz : z ∈ D) (V : Base) : A.nablaE F z V =
      ∑ i, (fderivWithin ℝ (fun y => g (A.Φ y) (A.spatialFrame i y) (F y)) D z V •
        A.spatialFrame i z + g (A.Φ z) (A.spatialFrame i z) (F z) •
          A.nablaE (A.spatialFrame i) z V) := by
  have he : ∀ y ∈ D, F y = ∑ i, g (A.Φ y) (A.spatialFrame i y) (F y) • A.spatialFrame i y :=
    fun y hy => (A.spatial_sum hy (hs y hy)).trans
      (Finset.sum_congr rfl fun i _ => by rw [A.metric.symm])
  have hh := full_combination (A := A) (Y := fun i => A.spatialFrame i)
    (c := fun i y => g (A.Φ y) (A.spatialFrame i y) (F y))
    (fun i => (A.regular_spatialFrame i).pair hF) (fun i => A.regular_spatialFrame i) hz V
  rw [A.nablaE_full hz,A.full_congr hz (eventually_nhdsWithin_of_forall he),hh,
    ← A.spatialMap_apply]
  simp only [map_sum,map_add,map_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [A.spatialMap_apply,A.spatialMap_apply,A.project_fix (A.spatialFrame_spatial i z hz),
    A.nablaE_full hz]

/-- The value of the product connection depends only on the values of both inputs. -/
theorem SmoothForm.slot {W : A.SliceForm} (hW : A.SmoothForm W) {F G : A.Section}
    (hF : A.Regular F) (hs : A.IsSpatial F) (hG : A.Regular G) (hr : A.IsSpatial G)
    (hz : z ∈ D) (V : Base) :
    A.slotDerivative W F G z V = A.nablaForm W z V (F z) (G z) := by
  let f (i : Fin 3) (y : Base) := g (A.Φ y) (A.spatialFrame i y) (F y)
  let h (i : Fin 3) (y : Base) := g (A.Φ y) (A.spatialFrame i y) (G y)
  have hf (i) : DifferentiableWithinAt ℝ (f i) D z :=
    ((A.regular_spatialFrame i).pair hF z hz).differentiableWithinAt (by simp)
  have hh (i) : DifferentiableWithinAt ℝ (h i) D z :=
    ((A.regular_spatialFrame i).pair hG z hz).differentiableWithinAt (by simp)
  have hw (i j) : DifferentiableWithinAt ℝ (A.formEntry W i j) D z :=
    (hW i j z hz).differentiableWithinAt (by simp)
  have he : ∀ y ∈ D, W y (F y) (G y) =
      (fun y => ∑ i, ∑ j, f i y * h j y * A.formEntry W i j y) y :=
    fun y hy => expand W hy (hs y hy) (hr y hy)
  have hd : fderivWithin ℝ (fun y => ∑ i, ∑ j, f i y * h j y * A.formEntry W i j y) D z V =
      ∑ i, ∑ j, (f i z * h j z * fderivWithin ℝ (A.formEntry W i j) D z V +
        A.formEntry W i j z * (f i z * fderivWithin ℝ (h j) D z V +
          h j z * fderivWithin ℝ (f i) D z V)) := by
    have hp := HasFDerivWithinAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
      HasFDerivWithinAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
        ((hf i).hasFDerivWithinAt.fun_mul (hh j).hasFDerivWithinAt).fun_mul
          (hw i j).hasFDerivWithinAt
    rw [hp.fderivWithin (A.unique hz)]
    simp only [sum_apply,add_apply,smul_apply,smul_eq_mul]
  rw [slotDerivative,fderivWithin_congr he (he z hz),hd,hF.nablaE_frame hs hz,
    hG.nablaE_frame hr hz,nablaForm_apply]
  have hF' : F z = ∑ i, f i z • A.spatialFrame i z := (A.spatial_sum hz (hs z hz)).trans
    (Finset.sum_congr rfl fun i _ => by rw [A.metric.symm])
  have hG' : G z = ∑ i, h i z • A.spatialFrame i z := (A.spatial_sum hz (hr z hz)).trans
    (Finset.sum_congr rfl fun i _ => by rw [A.metric.symm])
  have h₁ : W z (∑ i, (fderivWithin ℝ (f i) D z V • A.spatialFrame i z +
      f i z • A.nablaE (A.spatialFrame i) z V)) (G z) =
      ∑ i, ∑ j, h j z * (fderivWithin ℝ (f i) D z V * A.formEntry W i j z +
        f i z * W z (A.nablaE (A.spatialFrame i) z V) (A.spatialFrame j z)) := by
    rw [hG']
    simp only [map_sum,map_add,map_smul,sum_apply,add_apply,smul_apply,smul_eq_mul]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    rfl
  have h₂ : W z (F z) (∑ j, (fderivWithin ℝ (h j) D z V • A.spatialFrame j z +
      h j z • A.nablaE (A.spatialFrame j) z V)) =
      ∑ i, ∑ j, f i z * (fderivWithin ℝ (h j) D z V * A.formEntry W i j z +
        h j z * W z (A.spatialFrame i z) (A.nablaE (A.spatialFrame j) z V)) := by
    rw [hF']
    simp only [map_sum,map_add,map_smul,sum_apply,smul_apply,smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [formEntry]
    ring
  rw [h₁,h₂]
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [slotDerivative]
  change _ = f i z * h j z * (fderivWithin ℝ (A.formEntry W i j) D z V - _ - _)
  ring

variable (A)

/-- The form $\mathcal I W$ on the cylinder, $\langle(\mathcal I W)(Y),Z\rangle=W(IY,Z)$. -/
def transfer (W : A.SliceForm) : A.OneForm := fun z =>
  LinearMap.toContinuousLinearMap
    { toFun := fun Y => ∑ j, W z (A.identifyL z Y) (A.spatialFrame j z) • A.spatialFrame j z
      map_add' := fun Y Z => by simp only [map_add,add_apply,add_smul,Finset.sum_add_distrib]
      map_smul' := fun c Y => by
        simp only [map_smul,smul_apply,smul_assoc,Finset.smul_sum,RingHom.id_apply] }

theorem transfer_apply (W : A.SliceForm) (z Y : Base) : A.transfer W z Y =
    ∑ j, W z (A.identify z Y) (A.spatialFrame j z) • A.spatialFrame j z := rfl

theorem transfer_spatial (W : A.SliceForm) : A.IsSpatialForm (A.transfer W) := fun Y z hz => by
  change g (A.Φ z) (A.T (A.Φ z)) (A.transfer W z Y) = 0
  rw [A.transfer_apply,map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [map_smul,A.spatialFrame_spatial j z hz,smul_zero]

theorem transfer_pair (W : A.SliceForm) (hz : z ∈ D) (Y : Base) {Z : TangentSpace I (A.Φ z)}
    (hZ : g (A.Φ z) (A.T (A.Φ z)) Z = 0) :
    g (A.Φ z) (A.transfer W z Y) Z = W z (A.identify z Y) Z := by
  rw [A.transfer_apply]
  conv_rhs => rw [A.spatial_sum hz hZ]
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => by rw [A.metric.symm _ Z,mul_comm]

/-- Raising the output slot preserves the square sum of the entries. -/
theorem transfer_norm (W : A.SliceForm) (hz : z ∈ D) :
    ∑ i, A.lengthSq z (A.transfer W z (A.frame z i)) = ∑ i, ∑ j, A.formEntry W i j z ^ 2 := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [A.square_sum hz (A.transfer_spatial W _ z hz)]
  exact Finset.sum_congr rfl fun j _ => by
    rw [A.transfer_pair W hz _ (A.spatialFrame_spatial j z hz)]
    rfl

variable {A}

theorem SmoothForm.regular_transfer {W : A.SliceForm} (hW : A.SmoothForm W) {Y : Base → Base}
    (hY : ContDiffOn ℝ ∞ Y D) : A.Regular (fun y => A.transfer W y (Y y)) := by
  have hc (j : Fin 3) : ContDiffOn ℝ ∞
      (fun y => W y (A.identify y (Y y)) (A.spatialFrame j y)) D := by
    have he : ∀ y ∈ D, W y (A.identify y (Y y)) (A.spatialFrame j y) =
        ∑ i, g (A.Φ y) (A.spatialFrame i y) (A.identify y (Y y)) * A.formEntry W i j y :=
      fun y hy => by
        conv_lhs => rw [A.spatial_sum hy (A.identify_spatial hy (Y y))]
        simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul]
        exact Finset.sum_congr rfl fun i _ => by rw [A.metric.symm]; rfl
    exact (ContDiffOn.sum fun i _ => ((A.regular_spatialFrame i).pair
      (A.regular_identify hY)).mul (hW i j)).congr he
  have hs := (((A.regular_spatialFrame 0).smul (hc 0)).add
    ((A.regular_spatialFrame 1).smul (hc 1))).add ((A.regular_spatialFrame 2).smul (hc 2))
  exact hs.congr fun y _ => (A.transfer_apply W y (Y y)).trans (Fin.sum_univ_three _)

/-- The difference of the two derivatives is the difference of the connections. -/
theorem SmoothForm.transfer_deriv {W : A.SliceForm} (hW : A.SmoothForm W) (hz : z ∈ D)
    (V Y : Base) {Z : TangentSpace I (A.Φ z)} (hZ : g (A.Φ z) (A.T (A.Φ z)) Z = 0) :
    g (A.Φ z) (A.D (A.transfer W) z V Y) Z =
      A.nablaForm W z V (A.identify z Y) Z + W z (A.Q z V Y) Z := by
  let G : A.Section := fun y => ∑ j, g (A.Φ z) Z (A.spatialFrame j z) • A.spatialFrame j y
  have hG : A.Regular G := by
    have hs := (((A.regular_spatialFrame 0).smul
      (contDiffOn_const (c := g (A.Φ z) Z (A.spatialFrame 0 z)))).add
      ((A.regular_spatialFrame 1).smul (contDiffOn_const (c := g (A.Φ z) Z (A.spatialFrame 1 z))))).add
      ((A.regular_spatialFrame 2).smul (contDiffOn_const (c := g (A.Φ z) Z (A.spatialFrame 2 z))))
    exact hs.congr fun y _ => Fin.sum_univ_three _
  have hr : A.IsSpatial G := fun y hy => by
    simp only [G,map_sum,map_smul,A.spatialFrame_spatial _ y hy,smul_zero,Finset.sum_const_zero]
  have he : G z = Z := (A.spatial_sum hz hZ).symm
  have hY : A.Regular (fun y => A.transfer W y Y) :=
    hW.regular_transfer (Y := fun _ => Y) contDiffOn_const
  have hI : A.Regular (fun y => A.identify y Y) := A.regular_identify (V := fun _ => Y) contDiffOn_const
  have hI' : A.IsSpatial (fun y => A.identify y Y) := fun y hy => A.identify_spatial hy Y
  have hm := A.metricity hz (A.transfer_spatial W Y) hr (hY.diff hz) (hG.diff hz) V
  have hp : ∀ y ∈ D, g (A.Φ y) (A.transfer W y Y) (G y) =
      (fun y => W y (A.identify y Y) (G y)) y := fun y hy => A.transfer_pair W hy Y (hr y hy)
  rw [fderivWithin_congr hp (hp z hz),A.transfer_pair W hz Y (A.nablaE_spatial _ _ _),he] at hm
  have hd := hW.slot hI hI' hG hr hz V
  rw [slotDerivative,he] at hd
  rw [Data.D,Data.Q,map_sub,sub_apply,A.transfer_pair W hz _ hZ,map_sub,sub_apply]
  linear_combination hd - hm

variable (A)

private theorem lift_sharp (hz : z ∈ D) (ℓ : X → ℝ) :
    A.lengthSq z (A.lift z (A.sharp z ℓ)) = ∑ i, ℓ (A.axes z i) ^ 2 := by
  rw [lengthSq,A.lift_pair]
  simp only [sharp,map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,A.axes_ortho hz,mul_ite,
    mul_one,mul_zero,Fintype.sum_ite_eq',sq]

private theorem normal_sq (z : Base) (c : ℝ) :
    A.lengthSq z (c • N I g t u (A.Φ z)) = c ^ 2 := by
  rw [lengthSq,map_smul,map_smul,smul_apply,A.N_unit,smul_eq_mul,smul_eq_mul,mul_one,sq]

/-- The exact square sum of the difference of the connections. -/
theorem Q_square (hz : z ∈ D) : A.square A.Q z =
    2 * ((∑ i, ∑ j, A.kP z (A.axes z i) (A.axes z j) ^ 2) + ∑ j, A.κ z (A.axes z j) ^ 2) := by
  change ∑ i, ∑ j, A.lengthSq z (A.Q z (A.frame z i) (A.frame z j)) = _
  have h₀ : A.frame z 0 = A.generator z := rfl
  have hs (i : Fin 2) : A.frame z i.succ = (0,A.axes z i) := rfl
  simp only [Fin.sum_univ_succ (n := 2),h₀,hs,A.Q_generator_generator hz,A.Q_screen_generator hz,
    A.Q_generator_screen hz,A.Q_screen_screen hz,A.lift_sharp hz,A.normal_sq,neg_sq,
    Finset.sum_add_distrib]
  ring

/-- The transferred derivatives differ by at most a multiple of the second form. -/
theorem Q_bound (hz : z ∈ D) : √(A.square A.Q z) ≤ √2 * ‖A.kEntries z‖ := by
  have hk : ‖A.kEntries z‖ ^ 2 =
      ∑ i, ∑ j, A.k (A.Φ z) (A.spatialFrame i z) (A.spatialFrame j z) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
    simp only [kEntries,Real.norm_eq_abs,sq_abs]
  have h₀ : A.spatialFrame 0 z = N I g t u (A.Φ z) := A.identify_generator z
  have hs (i : Fin 2) : A.spatialFrame i.succ z = A.lift z (A.axes z i) := A.identify_screen z _
  have hh : (∑ i, ∑ j, A.kP z (A.axes z i) (A.axes z j) ^ 2) + ∑ j, A.κ z (A.axes z j) ^ 2 ≤
      ‖A.kEntries z‖ ^ 2 := by
    rw [hk]
    simp only [Fin.sum_univ_succ (n := 2),h₀,hs,Finset.sum_add_distrib]
    have h₁ : 0 ≤ ∑ i, A.k (A.Φ z) (A.lift z (A.axes z i)) (N I g t u (A.Φ z)) ^ 2 := by positivity
    have h₂ := sq_nonneg (A.k (A.Φ z) (N I g t u (A.Φ z)) (N I g t u (A.Φ z)))
    change (∑ i, ∑ j, A.k (A.Φ z) (A.lift z (A.axes z i)) (A.lift z (A.axes z j)) ^ 2) +
      ∑ j, A.k (A.Φ z) (N I g t u (A.Φ z)) (A.lift z (A.axes z j)) ^ 2 ≤ _
    linarith
  rw [Real.sqrt_le_left (by positivity),A.Q_square hz,mul_pow,Real.sq_sqrt (by norm_num)]
  linarith

/-- `st:fd109-1:cylinder-form-transfer`, on the whole closed cylinder. -/
theorem form_transfer {W : A.SliceForm} (hW : A.SmoothForm W) (hz : z ∈ D) :
    √(∑ i, A.lengthSq z (A.transfer W z (A.frame z i))) = √(∑ i, ∑ j, A.formEntry W i j z ^ 2) ∧
      (∀ (V Y : Base) (Z : TangentSpace I (A.Φ z)), g (A.Φ z) (A.T (A.Φ z)) Z = 0 →
        g (A.Φ z) (A.D (A.transfer W) z V Y) Z =
          A.nablaForm W z V (A.identify z Y) Z + W z (A.Q z V Y) Z) ∧
      √(A.square A.Q z) ≤ √2 * ‖A.kEntries z‖ :=
  ⟨congrArg _ (A.transfer_norm W hz),fun V Y _ hZ => hW.transfer_deriv hz V Y hZ,A.Q_bound hz⟩

end Curvature.Optical.Cylinder.Data
