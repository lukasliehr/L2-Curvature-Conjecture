import Curvature.Coulomb.Initial.CurvatureBound
import Curvature.Elliptic.ReferenceChart.Entries

/-!
# Curvature and constraints in a normal chart

Lemma `st:fd038-2:geometry`. The structure equations hold at every point of the closed slab, and
the time derivatives are taken in `[0,a]`. The pointwise bound for the coordinate Ricci tensor and
for the spacetime curvature in an adapted orthonormal frame has the constant `4590`. It uses only
the lower bound `½I ≤ g`.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology Matrix Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb.Initial

open Harmonic (X)
open Chart (Form ricci scalarCurvature scalarHessian scalarLaplace)
open Connection.Temporal (shape shapeTrace entriesL SlabFrame VacuumChart)
open NormalFoliation (slice square normSq)
open Optical
open Optical.NormalData (Event)
open Optical.NormalizedPhase.Interval
open Elliptic.ReferenceChart (CurvatureEntries curvature)
open Sobolev (axis classicalGradient)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

variable {J : Time.Domain} {P : SlabMetric J} {w : Event}

/-- The components `k^{ab} = g^{ac}g^{bd}k_{cd}`. -/
def raisedSecond (P : SlabMetric J) (w : Event) (a b : Fin 3) : ℝ :=
  ∑ c, ∑ d, (entriesL (P.h w))⁻¹ a c * (entriesL (P.h w))⁻¹ b d * shape P w (axis c) (axis d)

/-- The square `|k|_g² = k_{ab}k^{ab}`. -/
def secondSquare (P : SlabMetric J) (w : Event) : ℝ :=
  ∑ a, ∑ b, shape P w (axis a) (axis b) * raisedSecond P w a b

/-- The adapted frame `(T,e₁,e₂,e₃)` at a point. -/
def adapted (P : SlabMetric J) (w : Event) (e : Fin 3 → X) : Fin 4 → Event :=
  Fin.cons (P.T w) fun i => (0,e i)

/-- The 256 components of the spacetime curvature in the adapted frame. -/
def frameCurvature (P : SlabMetric J) (w : Event) (e : Fin 3 → X) : CurvatureEntries :=
  WithLp.toLp 2 fun x => slabValue P w (adapted P w e x.1) (adapted P w e x.2.1)
    (adapted P w e x.2.2.1) (adapted P w e x.2.2.2)

theorem matrix_norm_le {A : Matrix (Fin 3) (Fin 3) ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i j, |A i j| ≤ M) : ‖A‖ ≤ 3 * M := by
  refine (sq_le_sq₀ (norm_nonneg _) (by linarith)).mp ?_
  rw [frobenius_norm_sq]
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => sq_le_sq'
    (abs_le.mp (h i j)).1 (abs_le.mp (h i j)).2).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem array_norm_le {F : CurvatureEntries} {M : ℝ} (hM : 0 ≤ M) (h : ∀ x, |F x| ≤ M) :
    ‖F‖ ≤ 16 * M := by
  refine (sq_le_sq₀ (norm_nonneg _) (by linarith)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  refine (Finset.sum_le_sum fun x _ => sq_le_sq' (abs_le.mp (h x)).1
    (abs_le.mp (h x)).2).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

section Coordinates

variable (hw : w ∈ P.slab)
include hw

theorem normSq_sum : normSq P.h (shape P) w = secondSquare P w := by
  obtain ⟨U,n,h,B,hU⟩ := exists_localBlock hw
  have hz : w ∈ P.slab ∩ U := ⟨hw,hU⟩
  have hs := B.block.normSq_coordinates hU (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  simp_rw [B.block.raised_coordinates hU] at hs
  rw [normSq,NormalFoliation.shape,LocalBlock.gram_entries,B.spatial hz,B.second_eq hz] at hs
  simp only [OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply] at hs
  exact hs

theorem inverse_rate (a b : Fin 3) : HasDerivWithinAt (fun s => (leafGram P s w.2)⁻¹ a b)
    (2 * P.n w * raisedSecond P w a b) J.carrier w.1 := by
  unfold raisedSecond leafGram
  exact inverse_evolution hw a b

theorem square_sum (u v : X) : square P.h (shape P) w u v =
    ∑ c, ∑ d, shape P w u (axis c) * (entriesL (P.h w))⁻¹ c d * shape P w (axis d) v := by
  obtain ⟨U,n,h,B,hU⟩ := exists_localBlock hw
  have hz : w ∈ P.slab ∩ U := ⟨hw,hU⟩
  have hs := B.block.square_coordinates hU (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis u v
  rw [NormalFoliation.square_apply,NormalFoliation.shape,LocalBlock.gram_entries,B.spatial hz,
    B.second_eq hz] at hs
  simp only [OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply,Finset.mul_sum,
    ← mul_assoc] at hs
  exact hs

variable (hl : ∀ v, (1/2:ℝ) * ‖v‖ ^ 2 ≤ P.h w v v)
include hl

theorem ricci_matrix_le : ‖entriesL (ricci (slice P.h w.1) w.2)‖ ≤
    270 * (‖classicalGradient (classicalGradient (leafGram P w.1)) w.2‖ +
      ‖classicalGradient (leafGram P w.1) w.2‖ ^ 2) := by
  have hb := norm_nonneg (classicalGradient (classicalGradient (leafGram P w.1)) w.2)
  have ha := sq_nonneg ‖classicalGradient (leafGram P w.1) w.2‖
  have h := matrix_norm_le (A := entriesL (ricci (slice P.h w.1) w.2))
    (M := 18 * ‖classicalGradient (classicalGradient (leafGram P w.1)) w.2‖ +
      90 * ‖classicalGradient (leafGram P w.1) w.2‖ ^ 2) (by linarith) fun i j => by
    have h := leaf_ricci_le hw hl (axis i) (axis j)
    rw [Sobolev.norm_axis,Sobolev.norm_axis,mul_one,mul_one] at h
    exact h
  linarith

theorem frameCurvature_le (hv : P.lorentzian.toSmoothMetric.Vacuum)
    (hm : ∀ p ∈ P.slab, shapeTrace P p = 0) {e : Fin 3 → X} (he : ∀ i, P.h w (e i) (e i) = 1) :
    ‖frameCurvature P w e‖ ≤
      4320 * curvatureSize (leafGram P w.1) (leafSecond P w.1) w.2 := by
  have h := frame_components_le hw hl hv hm (f := adapted P w e) rfl (fun _ => rfl) he
  have hr := array_norm_le ((abs_nonneg _).trans (h 0 0 0 0)) (F := frameCurvature P w e)
    fun x => h x.1 x.2.1 x.2.2.1 x.2.2.2
  linarith

end Coordinates

/-- In a smooth adapted frame the array is the lowered curvature `F` of the connection. -/
theorem frameCurvature_eq {V : VacuumChart} {E : Fin 3 → Event → X} (h : SlabFrame V.space E)
    (q : V.J × X) : frameCurvature V.space (incl q) (fun i => E i (incl q)) =
      curvature fun μ ν => (VacuumChart.setting h).F μ ν q := by
  obtain ⟨U,n,g,B,hU⟩ := exists_localBlock (P := V.space) (incl_mem q)
  have he (μ : Fin 4) : dι q ((VacuumChart.setting h).e μ q) =
      adapted V.space (incl q) (fun i => E i (incl q)) μ := by
    refine Fin.cases ?_ (fun i => ?_) μ
    · exact (VacuumChart.setting_fields h q).1
    · exact (VacuumChart.setting_fields h q).2.1 i
  refine PiLp.ext fun x => Eq.trans ?_
    ((VacuumChart.setting h).four_eq_F x.1 x.2.1 x.2.2.1 x.2.2.2 q)
  change slabValue V.space (incl q) _ _ _ _ = _
  rw [B.value_eq ⟨incl_mem q,hU⟩,← he,← he,← he,← he]
  exact (B.curvature_eq q hU _ _ _ _).symm

/-- The structure equations at the point `(t,x)` of a normal chart. Here `g = V.space.h`,
`k = shape V.space` and `n = V.space.n`. -/
structure ChartEquations (V : VacuumChart) (t : ℝ) (x : X) : Prop where
  symmetric : ∀ u v, shape V.space (t,x) u v = shape V.space (t,x) v u
  scalar : scalarCurvature (slice V.space.h t) x = secondSquare V.space (t,x)
  divergence : ∀ v, ∑ a, ∑ b, (leafGram V.space t x)⁻¹ a b *
    secondDerivative V.space (t,x) (axis a) (axis b) v = 0
  metric_rate : ∀ u v, HasDerivWithinAt (fun s => V.space.h (s,x) u v)
    (-2 * V.space.n (t,x) * shape V.space (t,x) u v) (Icc 0 V.a) t
  inverse_rate : ∀ a b, HasDerivWithinAt (fun s => (leafGram V.space s x)⁻¹ a b)
    (2 * V.space.n (t,x) * raisedSecond V.space (t,x) a b) (Icc 0 V.a) t
  lapse : scalarLaplace (slice V.space.h t) (slice V.space.n t) x =
    V.space.n (t,x) * secondSquare V.space (t,x)
  second_rate : ∀ u v, HasDerivWithinAt (fun s => shape V.space (s,x) u v)
    (-scalarHessian (slice V.space.h t) (slice V.space.n t) x u v +
      V.space.n (t,x) * ricci (slice V.space.h t) x u v - 2 * V.space.n (t,x) *
        ∑ c, ∑ d, shape V.space (t,x) u (axis c) * (leafGram V.space t x)⁻¹ c d *
          shape V.space (t,x) (axis d) v) (Icc 0 V.a) t

/-- The structure equations of a vacuum normal chart, on the closed interval `[0,a]`. -/
theorem chart_equations (V : VacuumChart) {t : ℝ} (ht : t ∈ Icc 0 V.a) (x : X) :
    ChartEquations V t x where
  symmetric := second_symmetric (w := (t,x)) (V.mem ht x)
  scalar := by
    have h := hamiltonian (w := (t,x)) (V.mem ht x) V.vacuum V.maximal
    rw [normSq_sum (V.mem ht x)] at h
    exact h
  divergence := momentum (w := (t,x)) (V.mem ht x) V.vacuum V.maximal
  metric_rate := metric_evolution (w := (t,x)) (V.mem ht x)
  inverse_rate := inverse_rate (w := (t,x)) (V.mem ht x)
  lapse := by
    have h := lapse_equation (w := (t,x)) (V.mem ht x) V.vacuum V.maximal
    rw [normSq_sum (V.mem ht x)] at h
    exact h
  second_rate u v := by
    have h := second_evolution (w := (t,x)) (V.mem ht x) V.vacuum V.maximal u v
    rw [square_sum (V.mem ht x)] at h
    exact h

/-- Lemma `st:fd038-2:geometry`. The equations hold in every leaf. One absolute constant bounds
the coordinate Ricci tensor by the metric alone, and the Ricci tensor with the spacetime curvature
in any adapted orthonormal frame by `|D²g| + |Dg|² + |Dk| + |Dg||k| + |k|²`. -/
theorem chart_geometry :
    (∀ (V : VacuumChart) (t : ℝ), t ∈ Icc 0 V.a → ∀ x, ChartEquations V t x) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ (V : VacuumChart) (t : ℝ), t ∈ Icc 0 V.a → ∀ x,
      (∀ v, (1/2:ℝ) * ‖v‖ ^ 2 ≤ V.space.h (t,x) v v) →
      ‖entriesL (ricci (slice V.space.h t) x)‖ ≤
        C * (‖classicalGradient (classicalGradient (leafGram V.space t)) x‖ +
          ‖classicalGradient (leafGram V.space t) x‖ ^ 2) ∧
      ∀ e : Fin 3 → X, (∀ i j, V.space.h (t,x) (e i) (e j) = if i = j then 1 else 0) →
        ‖entriesL (ricci (slice V.space.h t) x)‖ + ‖frameCurvature V.space (t,x) e‖ ≤
          C * curvatureSize (leafGram V.space t) (leafSecond V.space t) x := by
  refine ⟨fun V t ht x => chart_equations V ht x,4590,by norm_num,fun V t ht x hl => ?_⟩
  have hr := ricci_matrix_le (V.mem ht x) hl
  have hb := norm_nonneg (classicalGradient (classicalGradient (leafGram V.space t)) x)
  have ha := sq_nonneg ‖classicalGradient (leafGram V.space t) x‖
  have hk₁ := norm_nonneg (classicalGradient (leafSecond V.space t) x)
  have hk := sq_nonneg ‖leafSecond V.space t x‖
  have hak := mul_nonneg (norm_nonneg (classicalGradient (leafGram V.space t) x))
    (norm_nonneg (leafSecond V.space t x))
  refine ⟨hr.trans (by linarith),fun e he => ?_⟩
  have hf := frameCurvature_le (V.mem ht x) hl V.vacuum V.maximal (e := e)
    fun i => (he i i).trans (if_pos rfl)
  refine (add_le_add hr hf).trans ?_
  simp only [curvatureSize]
  linarith

end Curvature.Coulomb.Initial
