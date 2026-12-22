import Curvature.Initial.Cap.Outer.Calculus

/-!
# Cartesian coefficient map of the exterior cap

Lemma 72.27, `st:fd096-3:outer-integrals`. The inputs are the metric,
the spatial covector of the phase, the first metric derivatives,
the ordinary spatial Hessian and the second form. The connection
and the covariant Hessian use the same metric. Both argument slots
are projected before taking any angular derivatives.
-/

open Filter Set Matrix
open scoped Matrix.Norms.Frobenius ContDiff Real Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.Cap.Outer
open RicciCoordinates (Mat Jet form form_apply coord)
open Parabolic.Graph (form_one)
open Sobolev (axis)

abbrev State := (Mat 3 × X) × Jet 3 × (I → I → ℝ) × Mat 3
abbrev Tag := Option I ⊕ Option (I × I)
abbrev Output := Tag → ℝ

namespace State
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 550000

def G (z : State) := z.1.1
def p (z : State) := z.1.2
def DG (z : State) := z.2.1
def Dp (z : State) := z.2.2.1
def k (z : State) := z.2.2.2

def square (z : State) := form (G z)⁻¹ (p z) (p z)
def U : Set State := {z | (G z).det ≠ 0 ∧ 0 < square z}

def a (z : State) := (√(square z))⁻¹
def Y (z : State) := a z • euclideanOperator (G z)⁻¹ (p z)
def P (z : State) (v : X) := v - form (G z) (Y z) v • Y z
def Hess (z : State) (i j : I) := Dp z i j -
  ∑ r, RicciCoordinates.G (G z)⁻¹ (DG z) r i j * p z r

def theta (z : State) (i j : I) := a z *
  ∑ r, ∑ s, Hess z r s * (P z (axis i) r * P z (axis j) s)

def t (z : State) := -(∑ i, ∑ j, (G z)⁻¹ i j *
  (theta z i j + form (k z) (P z (axis i)) (P z (axis j))))

def output (z : State) : Output
  | .inl none => a z
  | .inl (some i) => Y z i
  | .inr none => t z
  | .inr (some (i,j)) => theta z i j

def constant (M : Mat 3) (v : X) : State := ((M,v),0,0,0)

theorem constant_zero (M : Mat 3) (v : X) (i : Option (I × I)) :
    output (constant M v) (.inr i) = 0 := by
  rcases i with _|⟨i,j⟩ <;>
    simp [output,t,theta,Hess,Dp,DG,k,constant,RicciCoordinates.G,RicciCoordinates.L,form_apply]

theorem constant_flat {v : X} (hv : ‖v‖ = 1) :
    a (constant 1 v) = 1 ∧ Y (constant 1 v) = v := by
  have he : square (constant 1 v) = 1 := by
    change form (1:Mat 3)⁻¹ v v = _
    rw [inv_one,form_one,real_inner_self_eq_norm_sq,hv,one_pow]
  have ha : a (constant 1 v) = 1 := by rw [a,he,Real.sqrt_one,inv_one]
  refine ⟨ha,?_⟩
  rw [Y,ha,one_smul]
  change euclideanOperator (1:Mat 3)⁻¹ v = v
  rw [inv_one,euclideanOperator_one]

theorem G_smooth : ContDiff ℝ ∞ G := contDiff_fst.fst
theorem p_smooth : ContDiff ℝ ∞ p := contDiff_fst.snd
theorem k_smooth : ContDiff ℝ ∞ k := contDiff_snd.snd.snd

variable {z : State}

theorem inv_smooth (hu : (G z).det ≠ 0) : ContDiffAt ℝ ∞ (fun w => (G w)⁻¹) z := by
  have he := (G z).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hu)
  simp_rw [Matrix.nonsing_inv_eq_ringInverse]
  exact (contDiffAt_ringInverse ℝ he.unit).comp z G_smooth.contDiffAt

theorem form_smooth {A : State → Mat 3} {u v : State → X}
    (h : ContDiffAt ℝ ∞ A z) (hu : ContDiffAt ℝ ∞ u z) (hv : ContDiffAt ℝ ∞ v z) :
    ContDiffAt ℝ ∞ (fun w => form (A w) (u w) (v w)) z := by
  simp only [form_apply]
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    ((coord i j).contDiff.contDiffAt.comp z h).mul
      (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp z hu).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp z hv))

theorem square_smooth (hu : (G z).det ≠ 0) : ContDiffAt ℝ ∞ square z :=
  form_smooth (inv_smooth hu) p_smooth.contDiffAt p_smooth.contDiffAt

theorem open_U : IsOpen U := by
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨hg,hq⟩
  exact (G_smooth.continuous.matrix_det.continuousAt.eventually_ne hg).and
    ((square_smooth hg).continuousAt.eventually (lt_mem_nhds hq))

theorem mem_U (hg : (G z).PosDef) (hp : p z ≠ 0) : z ∈ U :=
  ⟨hg.det_pos.ne',Parabolic.Graph.form_positive hg.inv hp⟩

variable (hz : z ∈ U)
include hz

theorem a_smooth : ContDiffAt ℝ ∞ a z :=
  ((square_smooth hz.1).sqrt hz.2.ne').inv (Real.sqrt_pos.mpr hz.2).ne'

theorem Y_smooth : ContDiffAt ℝ ∞ Y z := by
  refine (a_smooth hz).smul ?_
  apply (contDiffAt_piLp 2).mpr
  intro i
  change ContDiffAt ℝ ∞ (fun w => ∑ j, (G w)⁻¹ i j * p w j) z
  exact ContDiffAt.sum fun j _ =>
    ((coord i j).contDiff.contDiffAt.comp z (inv_smooth hz.1)).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp z p_smooth.contDiffAt)

theorem P_smooth (v : X) : ContDiffAt ℝ ∞ (fun w => P w v) z :=
  contDiffAt_const.sub ((form_smooth G_smooth.contDiffAt (Y_smooth hz) contDiffAt_const).smul
    (Y_smooth hz))

theorem symbol_smooth (r i j : I) :
    ContDiffAt ℝ ∞ (fun w => RicciCoordinates.G (G w)⁻¹ (DG w) r i j) z := by
  have hh (i j l : I) : ContDiffAt ℝ ∞ (fun w => DG w i j l) z :=
    (coord j l).contDiff.contDiffAt.comp z
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => Mat 3) i).contDiff.contDiffAt.comp
        z contDiffAt_snd.fst)
  unfold RicciCoordinates.G RicciCoordinates.L
  exact contDiffAt_const.mul (ContDiffAt.sum fun a _ =>
    ((coord r a).contDiff.contDiffAt.comp z (inv_smooth hz.1)).mul
      (((hh i j a).add (hh j i a)).sub (hh a i j)))

theorem Hess_smooth (i j : I) : ContDiffAt ℝ ∞ (fun w => Hess w i j) z := by
  have hd : ContDiffAt ℝ ∞ (fun w => Dp w i j) z :=
    (contDiffAt_pi.mp ((contDiffAt_pi.mp
      (show ContDiffAt ℝ ∞ Dp z from contDiffAt_snd.snd.fst)) i)) j
  exact hd.sub (ContDiffAt.sum fun r _ =>
    (symbol_smooth hz r i j).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) r).contDiff.contDiffAt.comp z p_smooth.contDiffAt))

theorem theta_smooth (i j : I) : ContDiffAt ℝ ∞ (fun w => theta w i j) z :=
  (a_smooth hz).mul (ContDiffAt.sum fun r _ => ContDiffAt.sum fun s _ =>
    (Hess_smooth hz r s).mul
      (((EuclideanSpace.proj (𝕜 := ℝ) r).contDiff.contDiffAt.comp z (P_smooth hz (axis i))).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) s).contDiff.contDiffAt.comp z (P_smooth hz (axis j)))))

theorem t_smooth : ContDiffAt ℝ ∞ t z :=
  (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    ((coord i j).contDiff.contDiffAt.comp z (inv_smooth hz.1)).mul
      ((theta_smooth hz i j).add
        (form_smooth k_smooth.contDiffAt (P_smooth hz _) (P_smooth hz _)))).neg

omit hz in
theorem smooth_output : ContDiffOn ℝ ∞ output U := by
  refine open_U.contDiffOn_iff.mpr fun z hz => contDiffAt_pi.mpr ?_
  rintro (_|_) <;> rename_i i
  · rcases i with _|i
    · exact a_smooth hz
    · exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp z (Y_smooth hz)
  · rcases i with _|⟨i,j⟩
    · exact t_smooth hz
    · exact theta_smooth hz i j

end State
end Curvature.Initial.Cap.Outer
