import Curvature.Connection.Equations.ElectricEntry
import Curvature.Connection.Equations.First
import Curvature.Coulomb.Window.SmoothCap
import Curvature.Recovery.ArrayDual.Dual
import Curvature.Strategy.Framed.Estimates.LaplaceCommutator

/-!
# A scalar entry with low norms and contractions

Definition `st:fd171-2:entry`. The operators `Δ` of the leaves, `H = Δu + a·du` and `□` are written
in the adapted frame of the product. On the manifold of `st:connection:setting` they are the leaf
Laplacian and the trace of the covariant Hessian. The contractions are
`X_{ν;αβ} = ∑ (A_j)_{αβ} e_j e_ν u` over the independent lowered pairs and the tangent field with
the components `Y_i = ∑ 𝓡(e_i,T,e_j,T) e_j u`, whose leaf length is the square sum of these
components.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.Lapse

open Bel (ChartPoint ChartSpace)
open Framed (len)
open NormalizedPhase.Interval
open Strategy (Pair)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

variable {Λ L S m s U b : ℝ} {z : ChartPoint} {u : ChartPoint → ℝ}

namespace Framed

variable (B : Framed s)

/-! ### Operators -/

/-- `H = Δu + a·du` with the leaf Laplacian and `a = d log n`. -/
def spatialWave (u : ChartPoint → ℝ) (z : ChartPoint) : ℝ := B.lap u z + ∑ i, B.a i z * B.ds u i z

/-- The wave operator `□u = -T²u + Δu + a·du`. -/
def box (u : ChartPoint → ℝ) (z : ChartPoint) : ℝ := -B.dT (B.dT u) z + B.spatialWave u z

/-- The frame derivative `e_ν u`. -/
def along (ν : Fin 4) (u : ChartPoint → ℝ) (z : ChartPoint) : ℝ :=
  fderivWithin ℝ u (slab s) z (B.e ν z)

theorem along_zero (hz : z ∈ slab s) (u : ChartPoint → ℝ) : B.along 0 u z = B.dT u z :=
  congrArg (fderivWithin ℝ u (slab s) z) (B.e_zero hz)

theorem along_succ (i : Fin 3) (u : ChartPoint → ℝ) : B.along i.succ u = B.ds u i := rfl

variable (hu : ContDiffOn ℝ ∞ u (slab s))
include hu

theorem lap_smooth : ContDiffOn ℝ ∞ (B.lap u) (slab s) :=
  .sum fun l _ => (B.ds_smooth (B.ds_smooth hu l) l).add
    ((B.rotationTrace_smooth l).mul (B.ds_smooth hu l))

theorem spatialWave_smooth : ContDiffOn ℝ ∞ (B.spatialWave u) (slab s) :=
  (B.lap_smooth hu).add (.sum fun i _ => (B.a_smooth i).mul (B.ds_smooth hu i))

theorem box_smooth : ContDiffOn ℝ ∞ (B.box u) (slab s) :=
  (B.dT_smooth (B.dT_smooth hu)).neg.add (B.spatialWave_smooth hu)

theorem along_smooth (ν : Fin 4) : ContDiffOn ℝ ∞ (B.along ν u) (slab s) :=
  (hu.fderivWithin B.unique (by simp)).clm_apply (B.e_smooth ν)

/-! ### The operators of the setting -/

variable {B} {hm : B.Maximal}

/-- Functions that are smooth on the closed slab are smooth on the manifold with its two faces. -/
theorem setting_smooth : SmoothScalar NormalizedPhase.Interval.model
    (u ∘ incl : B.times × Angular.Space → ℝ) :=
  smooth_scalar fun _ hz => Coulomb.Window.Cap.germ B.length isOpen_univ hu hz

theorem setting_lap (q : B.times × Angular.Space) :
    (setting hm).lap (u ∘ incl) q = B.lap u (incl q) := by
  have h (i : Fin 3) : (fun p => (setting hm).d (u ∘ incl) p i) = B.ds u i ∘ incl :=
    funext fun p => setting_ds p hu i
  have hb (l : Fin 3) : (setting hm).beta l q = -B.rotationTrace l (incl q) := by
    rw [Connection.Setting.beta,rotationTrace,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (((setting hm).skew_entries q _).2.1 l i).trans
      (congrArg (fun M : Connection.Mat => -M i.succ l.succ) (setting_A i.succ q))
  rw [Connection.Setting.lap_eq_div,Connection.Setting.divSpace,lap,Finset.sum_add_distrib,
    sub_eq_add_neg,← Finset.sum_neg_distrib]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) (Finset.sum_congr rfl fun i _ => ?_)
  · rw [h]
    exact setting_ds q (B.ds_smooth hu i) i
  · rw [hb,setting_ds q hu]
    ring

theorem setting_dotA (q : B.times × Angular.Space) :
    (setting hm).dotA (u ∘ incl) q = ∑ i, B.a i (incl q) * B.ds u i (incl q) :=
  Finset.sum_congr rfl fun i _ => congrArg₂ (· * ·) (setting_a q i) (setting_ds q hu i)

theorem setting_dT_fun : (setting hm).T (u ∘ incl) = B.dT u ∘ incl :=
  funext fun q => setting_dT q hu

/-- The operator `□` of the slab is the trace of the covariant Hessian. -/
theorem setting_box (q : B.times × Angular.Space) :
    (setting hm).box (u ∘ incl) q = B.box u (incl q) := by
  rw [(setting hm).wave_splitting (setting_smooth hu),
    setting_dT_fun hu,setting_dT q (B.dT_smooth hu),setting_lap hu,setting_dotA hu,add_assoc]
  rfl

omit hu in
/-- The entry `E_ij = 𝓡(e_i,T,e_j,T)`. -/
theorem setting_electric (q : B.times × Angular.Space) (i j : Fin 3) :
    (setting hm).electric i j q = B.R (i.succ,0,j.succ,0) (incl q) := by
  rw [Connection.Setting.electric_four]
  refine (field_four q _ _ _ _).trans ?_
  rw [dι_e,dι_e,dι_e]
  rfl

/-! ### The two contractions -/

omit hu
variable (B)

/-- `X_{ν;αβ} = ∑ (A_j)_{αβ} e_j e_ν u` over the independent lowered pairs `α < β`. -/
def contractionX (u : ChartPoint → ℝ) (a : Fin 4 × Pair) (z : ChartPoint) : ℝ :=
  ∑ j : Fin 3, B.pairs (j,a.2) z * B.ds (B.along a.1 u) j z

/-- `Y_i = ∑ E_ij e_j u` with `E_ij = 𝓡(e_i,T,e_j,T)`. -/
def contractionY (u : ChartPoint → ℝ) (i : Fin 3) (z : ChartPoint) : ℝ :=
  ∑ j : Fin 3, B.R (i.succ,0,j.succ,0) z * B.ds u j z

/-- The leaf tangent field `(E·du)♯` with the components `Y_i`. -/
def fieldY (u : ChartPoint → ℝ) (z : ChartPoint) : ChartSpace :=
  ∑ i : Fin 3, B.contractionY u i z • (B.e i.succ z).2

/-- The leaf length of a tangent field is the square sum of its components in the frame. -/
theorem tangentLength_frame (q : Fin 3 → ChartPoint → ℝ) (hz : z ∈ slab s) :
    B.tangentLength (fun y => ∑ i, q i y • (B.e i.succ y).2) z = len q z := by
  have h (i j : Fin 3) : B.g z (B.e i.succ z).2 (B.e j.succ z).2 = if i = j then 1 else 0 := by
    have h := B.leafFrame_ortho hz i j
    rwa [B.leafFrame_apply hz,B.leafFrame_apply hz] at h
  rw [Fields.tangentLength,len,DivCurl.arrayNorm]
  refine congrArg Real.sqrt ?_
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,h,mul_ite,mul_one,
    mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,sq]

theorem fieldY_length (u : ChartPoint → ℝ) (hz : z ∈ slab s) :
    B.tangentLength (B.fieldY u) z = len (B.contractionY u) z :=
  B.tangentLength_frame (B.contractionY u) hz

/-- The leaf length of `Y` has the norm of its components. -/
theorem bulk_fieldY (u : ChartPoint → ℝ) :
    B.bulk (fun _ : Unit => B.tangentLength (B.fieldY u)) = B.bulk (B.contractionY u) := by
  refine eLpNorm_congr_ae ?_
  have hs : ∀ᵐ z ∂B.dV, z ∈ slab s := by
    refine (withDensity_absolutelyContinuous _ _).ae_le ?_
    exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc) |>.mono
      fun z hz => ⟨hz,mem_univ _⟩
  filter_upwards [hs] with z hz
  rw [Fields.len_unit,B.fieldY_length u hz,abs_of_nonneg (len_nonneg _ _)]

theorem contractionX_smooth (hu : ContDiffOn ℝ ∞ u (slab s)) (a : Fin 4 × Pair) :
    ContDiffOn ℝ ∞ (B.contractionX u a) (slab s) :=
  .sum fun j _ => (B.pairs_smooth (j,a.2)).mul (B.ds_smooth (B.along_smooth hu a.1) j)

theorem contractionY_smooth (hu : ContDiffOn ℝ ∞ u (slab s)) (i : Fin 3) :
    ContDiffOn ℝ ∞ (B.contractionY u i) (slab s) :=
  .sum fun j _ => (B.R_smooth _).mul (B.ds_smooth hu j)

end Framed

/-! ### The datum -/

/-- **Definition** `st:fd171-2:entry`. A smooth scalar on `[0,S] × ℝ³` with the low bounds at the
size `m` and the factor `U`, and with the two contractions bounded by `b` in `L²(dV)`. A list of
fields costs the sum of the individual norms, and `F = □u` is `Framed.box`. -/
structure ScalarEntry (D : LowForcingData Λ L S m) (U b : ℝ) (u : ChartPoint → ℝ) : Prop where
  one_le_U : 1 ≤ U
  size_le : m^2 ≤ b
  smooth : ContDiffOn ℝ ∞ u (slab S)
  low : D.mixed ⊤ 2 (D.ds u) + (D.mixed ⊤ 6 (D.ds u) + D.mixed ⊤ 6 (fun _ : Unit => D.dT u)) +
    (D.mixed ⊤ 2 (fun _ : Unit => D.spatialWave u) + D.mixed ⊤ 2 (D.hessArray u) +
      D.mixed ⊤ 2 (D.ds (D.dT u)) + D.mixed ⊤ 2 (D.dt (D.ds u))) ≤ ENNReal.ofReal (U*m)
  potential : D.bulk (D.contractionX u) ≤ ENNReal.ofReal b
  electric : D.bulk (fun _ : Unit => D.tangentLength (D.fieldY u)) ≤ ENNReal.ofReal b

namespace ScalarEntry

variable {D : LowForcingData Λ L S m} (H : ScalarEntry D U b u)

/-- The single bounds of the low norms. -/
structure Bounds (D : LowForcingData Λ L S m) (U : ℝ) (u : ChartPoint → ℝ) : Prop where
  gradient : D.mixed ⊤ 2 (D.ds u) ≤ ENNReal.ofReal (U*m)
  gradient_six : D.mixed ⊤ 6 (D.ds u) ≤ ENNReal.ofReal (U*m)
  time_six : D.mixed ⊤ 6 (fun _ : Unit => D.dT u) ≤ ENNReal.ofReal (U*m)
  spatial : D.mixed ⊤ 2 (fun _ : Unit => D.spatialWave u) ≤ ENNReal.ofReal (U*m)
  hessian : D.mixed ⊤ 2 (D.hessArray u) ≤ ENNReal.ofReal (U*m)
  gradient_time : D.mixed ⊤ 2 (D.ds (D.dT u)) ≤ ENNReal.ofReal (U*m)
  time_gradient : D.mixed ⊤ 2 (D.dt (D.ds u)) ≤ ENNReal.ofReal (U*m)

include H

theorem bounds : Bounds D U u := by
  obtain ⟨h₁,h₂⟩ := split_le H.low
  obtain ⟨h₁,h₃⟩ := split_le h₁
  obtain ⟨h₃,h₄⟩ := split_le h₃
  obtain ⟨h₂,h₅⟩ := split_le h₂
  obtain ⟨h₂,h₆⟩ := split_le h₂
  obtain ⟨h₂,h₇⟩ := split_le h₂
  exact ⟨h₁,h₃,h₄,h₂,h₇,h₆,h₅⟩

/-- The square sum of the components of `Y` has the bound of the leaf length. -/
theorem electric_components : D.bulk (D.contractionY u) ≤ ENNReal.ofReal b :=
  (D.bulk_fieldY u).symm.trans_le H.electric

theorem size_nonneg : 0 ≤ b := (sq_nonneg m).trans H.size_le

end ScalarEntry

end Curvature.Optical.Lapse
