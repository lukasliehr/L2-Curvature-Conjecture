import Curvature.Geometry.RicciCoordinates
import Curvature.Weighted.MatrixInverse
import Curvature.LinearAlgebra.Determinant

/-!
# Coordinate condition for harmonicity at first regularity

`st:harmonic-a:harmonic-condition`. Only one continuous derivative of the
metric is used. The contraction is evaluated in the same conventions as
the second-order Cartesian Ricci formula.
-/

open Filter Set Finset
open scoped Matrix Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.RicciCoordinates

variable {g : X 3 → Mat 3} {Ω : Set (X 3)} {x : X 3}

def density (g : X 3 → Mat 3) (y : X 3) := Real.sqrt (g y).det

def flux (g : X 3 → Mat 3) (a b : Fin 3) (y : X 3) := density g y * (g y)⁻¹ a b

def laplace (g : X 3 → Mat 3) (f : X 3 → ℝ) (x : X 3) :=
  (density g x)⁻¹ * ∑ a, part a (fun y => ∑ b, flux g a b y * part b f y) x

def densityTrace (B : Mat 3) (H : Jet 3) (k : Fin 3) :=
  (1 / 2 : ℝ) * ∑ i, ∑ j, B i j * H k i j

def raisedGauge (g : X 3 → Mat 3) (k : Fin 3) (x : X 3) :=
  ∑ j, (g x)⁻¹ k j * gauge g j x

structure Metric₁ (g : X 3 → Mat 3) (Ω : Set (X 3)) : Prop where
  isOpen : IsOpen Ω
  regular : ContDiffOn ℝ 1 g Ω
  pos : ∀ x ∈ Ω, (g x).PosDef

private theorem line {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u : X 3 → V} (hu : DifferentiableAt ℝ u x) (k : Fin 3) :
    HasDerivAt (fun t : ℝ => u (x + t • axis k)) (part k u x) 0 := by
  have hc : HasDerivAt (fun t : ℝ => x + t • axis k) (axis k) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const (axis k)).const_add x)
  exact (show HasFDerivAt u (fderiv ℝ u x) (x + (0:ℝ) • axis k) by
    simpa using hu.hasFDerivAt).comp_hasDerivAt 0 hc

namespace Metric₁

variable (h : Metric₁ g Ω)
include h

theorem symm (hx : x ∈ Ω) : (g x).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (h.pos x hx).isHermitian

theorem diff (hx : x ∈ Ω) : DifferentiableAt ℝ g x :=
  (h.regular.contDiffAt (h.isOpen.mem_nhds hx)).differentiableAt one_ne_zero

theorem inverse_regular : ContDiffOn ℝ 1 (fun t => (g t)⁻¹) Ω :=
  (Weighted.matrix_inverse h.isOpen le_rfl h.regular (fun y hy => (h.pos y hy).det_pos.ne')).1

theorem inverse_partial (hx : x ∈ Ω) (k : Fin 3) :
    part k (fun y => (g y)⁻¹) x = D (g x)⁻¹ (grad g x) k := by
  have he := (Weighted.matrix_inverse h.isOpen le_rfl h.regular
    (fun y hy => (h.pos y hy).det_pos.ne')).2 x hx (axis k)
  simpa only [part, grad, D, neg_mul] using! he

theorem density_pos (hx : x ∈ Ω) : 0 < density g x := Real.sqrt_pos.mpr (h.pos x hx).det_pos

theorem density_regular : ContDiffOn ℝ 1 (density g) Ω := by
  have hc : ContDiffOn ℝ 1 (fun y => (g y).det) Ω := by
    simp only [Matrix.det_apply']
    exact ContDiffOn.sum fun _ _ => contDiffOn_const.mul
      (contDiffOn_prod fun i _ => coord_regular h.regular _ _)
  exact hc.sqrt fun t ht => (h.pos t ht).det_pos.ne'

theorem density_derivative (hx : x ∈ Ω) (k : Fin 3) :
    part k (density g) x = density g x * densityTrace (g x)⁻¹ (grad g x) k := by
  have hh := line (h.diff hx) k
  have hdet := hasDerivAt_det hh (by simpa using (h.pos x hx).det_pos.ne')
  have hp := (h.pos x hx).det_pos
  have hsq := hdet.sqrt (by simpa using hp.ne')
  simp only [zero_smul,add_zero] at hsq
  have hv := line ((h.density_regular.contDiffAt (h.isOpen.mem_nhds hx)).differentiableAt
    one_ne_zero) k
  have ht : ((g x)⁻¹ * part k g x).trace = 2 * densityTrace (g x)⁻¹ (grad g x) k := by
    rw [Matrix.trace,densityTrace,← mul_assoc,show (2:ℝ)*(1/2) = 1 by norm_num,one_mul]
    have hs := part_symm h.isOpen (h.diff hx) (fun _ => h.symm) hx k
    simp only [Matrix.diag_apply, Matrix.mul_apply, grad]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
      congrArg ((g x)⁻¹ i j * ·) (hs.apply i j)
  rw [hv.unique hsq,ht,density]
  have hpos := Real.sqrt_pos.mpr hp
  field_simp
  rw [Real.sq_sqrt hp.le, mul_comm]

theorem log_density (hx : x ∈ Ω) (k : Fin 3) :
    part k (fun y => Real.log (density g y)) x = densityTrace (g x)⁻¹ (grad g x) k := by
  have hp := h.density_pos hx
  have hd := (h.density_regular.contDiffAt (h.isOpen.mem_nhds hx)).differentiableAt one_ne_zero
  have he := (line hd k).log (by simpa using hp.ne')
  simp only [zero_smul,add_zero] at he
  rw [(line (hd.log hp.ne') k).unique he, h.density_derivative hx]
  exact mul_div_cancel_left₀ _ hp.ne'

theorem gamma_continuous (k i j : Fin 3) : ContinuousOn (Γ g k i j) Ω := by
  have hd (p i j : Fin 3) : ContinuousOn (fun x => grad g x p i j) Ω :=
    (coord i j).continuous.comp_continuousOn
      ((h.regular.continuousOn_fderiv_of_isOpen h.isOpen le_rfl).clm_apply continuousOn_const)
  exact continuousOn_const.mul (continuousOn_finsetSum _ fun l _ =>
    (coord_regular h.inverse_regular k l).continuousOn.mul
      (((hd i j l).add (hd j i l)).sub (hd l i j)))

theorem contraction (hx : x ∈ Ω) (k : Fin 3) :
    (∑ a, ∑ b, (g x)⁻¹ a b * Γ g k a b x) = raisedGauge g k x := by
  let B := (g x)⁻¹
  let H := grad g x
  have hs : B.IsSymm := (h.symm hx).inv
  change (∑ a, ∑ b, B a b * G B H k a b) =
    ∑ j, B k j * ∑ a, ∑ b, B a b * (H a b j - 1/2 * H j a b)
  simp only [G, L, mul_sum]
  have perm (A : Fin 3 → Fin 3 → Fin 3 → ℝ) :
      ∑ a, ∑ b, ∑ j, A a b j = ∑ j, ∑ a, ∑ b, A a b j := by
    rw [sum_comm (f := fun j a => ∑ b, A a b j)]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [perm]
  refine sum_congr rfl fun j _ => ?_
  have he : (∑ a, ∑ b, B a b * H b a j) = ∑ a, ∑ b, B a b * H a b j := by
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [hs.apply a b]
  have hz : (∑ a, ∑ b, B a b * (H b a j - H a b j)) = 0 := by
    simp only [mul_sub, sum_sub_distrib, he, sub_self]
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib]
  calc
    _ = (1/2:ℝ) * B k j * ∑ a, ∑ b, B a b * (H b a j - H a b j) := by
      rw [mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [← sum_sub_distrib, mul_sum]
      exact sum_congr rfl fun b _ => by ring
    _ = 0 := by rw [hz, mul_zero]

theorem contracted_flux (hx : x ∈ Ω) (b : Fin 3) :
    (∑ a, (densityTrace (g x)⁻¹ (grad g x) a * (g x)⁻¹ a b +
      D (g x)⁻¹ (grad g x) a a b)) = -raisedGauge g b x := by
  let B := (g x)⁻¹
  let H := grad g x
  have hs : B.IsSymm := (h.symm hx).inv
  change (∑ a, (densityTrace B H a * B a b + D B H a a b)) =
    -(∑ j, B b j * ∑ a, ∑ i, B a i * (H a i j - 1/2 * H j a i))
  have hd : (∑ a, D B H a a b) = -(∑ j, B b j * ∑ a, ∑ i, B a i * H a i j) := by
    simp only [D, Matrix.neg_apply, Matrix.mul_apply, sum_neg_distrib]
    rw [sum_comm]
    refine congrArg Neg.neg (sum_congr rfl fun j _ => ?_)
    rw [mul_sum]
    exact sum_congr rfl fun a _ => by rw [hs.apply b j, mul_comm]
  rw [sum_add_distrib, hd, ← sum_neg_distrib, ← sum_add_distrib, ← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [densityTrace,hs.apply b j]
  simp only [mul_sub, sum_sub_distrib, mul_left_comm _ (1/2:ℝ), ← mul_sum]
  ring

theorem flux_diff (hx : x ∈ Ω) (a b : Fin 3) :
    DifferentiableAt ℝ (flux g a b) x :=
  ((h.density_regular.mul (coord_regular h.inverse_regular a b)).contDiffAt
    (h.isOpen.mem_nhds hx)).differentiableAt one_ne_zero

theorem flux_partial (hx : x ∈ Ω) (a b : Fin 3) :
    part a (flux g a b) x =
      density g x * (densityTrace (g x)⁻¹ (grad g x) a * (g x)⁻¹ a b +
        D (g x)⁻¹ (grad g x) a a b) := by
  have hd := (h.density_regular.contDiffAt (h.isOpen.mem_nhds hx)).differentiableAt one_ne_zero
  have hb := ((coord_regular h.inverse_regular a b).contDiffAt (h.isOpen.mem_nhds hx)).differentiableAt
    one_ne_zero
  have hi := (h.inverse_regular.contDiffAt (h.isOpen.mem_nhds hx)).differentiableAt one_ne_zero
  have he : part a (flux g a b) x = part a (density g) x * (g x)⁻¹ a b +
      density g x * part a (fun y => (g y)⁻¹ a b) x := by
    unfold flux
    rw [part, fderiv_fun_mul hd hb, add_apply, smul_apply, smul_apply, smul_eq_mul,
      smul_eq_mul, part, part, add_comm, mul_comm ((g x)⁻¹ a b)]
  rw [he, h.density_derivative hx, part_coord hi, h.inverse_partial hx]
  ring

theorem divergence_flux (hx : x ∈ Ω) (b : Fin 3) :
    ∑ a, part a (flux g a b) x = -(density g x * raisedGauge g b x) := by
  simp only [h.flux_partial hx, ← mul_sum, h.contracted_flux hx, mul_neg]

private theorem product_row (hx : x ∈ Ω) {f : X 3 → ℝ} (hf : ContDiffOn ℝ 2 f Ω)
    (a : Fin 3) :
    part a (fun y => ∑ b, flux g a b y * part b f y) x =
      ∑ b, (part a (flux g a b) x * part b f x + flux g a b x * part a (part b f) x) := by
  have hd (b : Fin 3) : DifferentiableAt ℝ (part b f) x := by
    have hc : ContDiffOn ℝ 1 (part b f) Ω :=
      (hf.fderiv_of_isOpen h.isOpen (by norm_num : (1:ℕ∞ω) + 1 ≤ 2)).clm_apply contDiffOn_const
    exact (hc.contDiffAt (h.isOpen.mem_nhds hx)).differentiableAt one_ne_zero
  have hp (b : Fin 3) : DifferentiableAt ℝ (fun y => flux g a b y * part b f y) x :=
    (h.flux_diff hx a b).mul (hd b)
  rw [part, fderiv_fun_sum (fun b _ => hp b), _root_.sum_apply]
  refine sum_congr rfl fun b _ => ?_
  rw [fderiv_fun_mul (h.flux_diff hx a b) (hd b), add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul]
  simp only [part]
  ring

theorem laplace_formula (hx : x ∈ Ω) {f : X 3 → ℝ} (hf : ContDiffOn ℝ 2 f Ω) :
    laplace g f x = (∑ a, ∑ b, (g x)⁻¹ a b * part a (part b f) x) -
      ∑ k, raisedGauge g k x * part k f x := by
  have hu : (∑ a, ∑ b, part a (flux g a b) x * part b f x) =
      -(density g x * ∑ k, raisedGauge g k x * part k f x) := by
    rw [sum_comm]
    simp only [← sum_mul, h.divergence_flux hx, neg_mul, mul_assoc, sum_neg_distrib, ← mul_sum]
  have hv : (∑ a, ∑ b, flux g a b x * part a (part b f) x) =
      density g x * ∑ a, ∑ b, (g x)⁻¹ a b * part a (part b f) x := by
    simp only [flux, mul_assoc, ← mul_sum]
  simp only [laplace, h.product_row hx hf, sum_add_distrib]
  rw [hu,hv,add_comm,← sub_eq_add_neg, ← mul_sub, inv_mul_cancel_left₀ (h.density_pos hx).ne']

omit h in
theorem part_projection (i k : Fin 3) (y : X 3) :
    part i (fun z => z k) y = if i = k then 1 else 0 := by
  let L : X 3 →L[ℝ] ℝ := EuclideanSpace.proj k
  change fderiv ℝ L y (axis i) = _
  rw [L.hasFDerivAt.fderiv]
  simp [L, axis, eq_comm]

theorem laplace_projection (hx : x ∈ Ω) (k : Fin 3) :
    laplace g (fun z => z k) x = -raisedGauge g k x := by
  have hf : ContDiffOn ℝ 2 (fun z : X 3 => z k) Ω := by fun_prop
  rw [h.laplace_formula hx hf]
  have hp (b : Fin 3) : part b (fun z => z k) = fun _ => if b = k then 1 else 0 :=
    funext (part_projection b k)
  simp_rw [hp]
  simp [part, mul_ite]

theorem harmonic_iff (hx : x ∈ Ω) :
    (∀ k : Fin 3, laplace g (fun z => z k) x = 0) ↔ ∀ j, gauge g j x = 0 := by
  simp_rw [h.laplace_projection hx, neg_eq_zero]
  let v := fun j => gauge g j x
  constructor
  · intro he
    have hz : (g x)⁻¹ *ᵥ v = 0 := funext he
    have ht := congrArg (fun w => g x *ᵥ w) hz
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr (h.pos x hx).det_pos.ne'), Matrix.one_mulVec, Matrix.mulVec_zero] at ht
    exact fun j => congrFun ht j
  · intro hz k
    simp [raisedGauge, hz]

end Metric₁
end Curvature.RicciCoordinates
