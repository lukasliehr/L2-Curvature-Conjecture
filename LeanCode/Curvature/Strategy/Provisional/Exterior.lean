import Curvature.Dispersive.Rays.Datum
import Curvature.Initial.Cap.Data
import Curvature.Initial.SignedChart.Sign
import Curvature.Optical.AngularGeometry.CurvatureFields
import Curvature.Optical.PhaseSlab.Norms
import Curvature.Strategy.Provisional.Preparation

/-!
# Exterior data for the transported faces

Definition 152.10, `st:fm152-2:exterior-data`. A transported datum over `[0,S]` starts from the
physical pair and the seed of a cap input. On the dyadic annuli its metric, lapse, momenta, second
form and curvature have Cartesian jets bounded by a weighted square summable sequence. Arrays carry
Euclidean square sums, and the curvature is measured in the observer metric `𝐠 + 2T♭⊗T♭`.
-/

open Filter Module Set
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum)
open Initial.Annulus (CutoffInput Parameters)
open Initial.Cap (ordered)
open Initial.SignedChart (argument)
open Optical.NormalData (Event Sign plus minus)
open Optical.PhaseSlab (size)
open RicciCoordinates (form)
open Sobolev (axis)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {S : ℝ}

/-- The annulus `A_j = {2^j ≤ |x| ≤ 2^{j+1}}`. -/
def annulus (j : ℕ) : Set Space := {x | 2^j ≤ ‖x‖ ∧ ‖x‖ ≤ 2^(j+1)}

section Arrays
variable (T : TransportedDatum S) (σ : Sign) (θ : Sphere) (t : ℝ) (x : Space)

/-- The Cartesian entries of a bilinear form. -/
def entries (F : Chart.Form Space) : EuclideanSpace ℝ (Fin 3 × Fin 3) :=
  WithLp.toLp 2 fun a => F (axis a.1) (axis a.2)

/-- The Euclidean metric has the entries of the identity matrix `I`. -/
theorem entries_identity (i j : Fin 3) :
    entries (innerSL ℝ) (i,j) = if i = j then 1 else 0 := by
  change (innerSL ℝ (axis i) (axis j) : ℝ) = _
  simp [axis,EuclideanSpace.inner_single_left,PiLp.single_apply]

/-- The arrays `(g_ij)` and `(k_ij)` on a slice. -/
def metricEntries (x : Space) : EuclideanSpace ℝ (Fin 3 × Fin 3) := entries (T.slab.h t x)
def secondEntries (x : Space) : EuclideanSpace ℝ (Fin 3 × Fin 3) := entries (T.slab.k (t,x))

/-- The column `p_σ` of Cartesian components of `D_x v_σ`. -/
def column (x : Space) : Space := WithLp.toLp 2 fun i => T.momentum σ (t,x) θ (axis i)

theorem column_inner (w : Space) : T.momentum σ (t,x) θ w = ⟪column T σ θ t x,w⟫ := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr w,map_sum]
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,smul_eq_mul,EuclideanSpace.basisFun_apply]
  rfl

/-- The sum `|D_x^l(g,n,p_σ)|` over the listed fields. -/
def jet (l : ℕ) : ℝ := ‖ordered l (metricEntries T t) x‖ +
  ‖ordered l (fun y => T.slab.n (t,y)) x‖ + ‖ordered l (column T σ θ t) x‖

/-- The sum `Σ_{l=1}^a |D_x^l(g,n,p_σ)| + Σ_{l=0}^b |D_x^l k|`. -/
def jets (a b : ℕ) : ℝ := ∑ l ∈ Finset.Icc 1 a, jet T σ θ t x l +
  ∑ l ∈ Finset.range (b+1), ‖ordered l (secondEntries T t) x‖

/-- The observer lengths of the spacetime curvature and of its covariant derivative. -/
def curvatureLength : ℝ := size T.slab (t,x) (T.slab.riem (t,x))
def curvatureGradient : ℝ := size T.slab (t,x) (T.slab.covT (t,x) T.slab.riem).uncurryLeft

theorem jet_nonneg (l : ℕ) : 0 ≤ jet T σ θ t x l := by unfold jet; positivity

theorem jets_nonneg (a b : ℕ) : 0 ≤ jets T σ θ t x a b :=
  add_nonneg (Finset.sum_nonneg fun l _ => jet_nonneg T σ θ t x l)
    (Finset.sum_nonneg fun _ _ => norm_nonneg _)

/-- Lower orders have smaller sums. -/
theorem jets_mono {a b a' b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') :
    jets T σ θ t x a b ≤ jets T σ θ t x a' b' :=
  add_le_add (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right ha)
      fun l _ _ => jet_nonneg T σ θ t x l)
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hb))
      fun _ _ _ => norm_nonneg _)

theorem curvatureLength_nonneg : 0 ≤ curvatureLength T t x := Optical.PhaseSlab.size_nonneg _ _
theorem curvatureGradient_nonneg : 0 ≤ curvatureGradient T t x :=
  Optical.PhaseSlab.size_nonneg _ _

end Arrays

/-- The datum starts from the physical pair `(g_J(4x),4k_J(4x))` of the input and from its seed. -/
structure CapValues (P : Preparation p) (D : CutoffInput p) (hs : D.d.η.toReal ≤ P.threshold)
    (T : TransportedDatum S) : Prop where
  metric : ∀ x : Space, T.slab.h 0 x = form (D.h x)
  second : ∀ x u v : Space, T.slab.k (0,x) u v = form (D.l x) u v
  incoming : ∀ (x : Space) (θ : Sphere), T.u minus (0,x,θ) = P.U D hs (x,θ)
  outgoing : ∀ (x : Space) (θ : Sphere), T.u plus (0,x,θ) = -P.U D hs (x,-θ)

/-- The functions `v_σ = σu_σ` start from `-U(x,-σω)`. -/
theorem CapValues.v {P : Preparation p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold}
    {T : TransportedDatum S} (h : CapValues P D hs T) (σ : Sign) (x : Space) (θ : Sphere) :
    T.v σ (0,x) θ = -P.U D hs (x,-argument σ θ) := by
  rcases Optical.NormalData.signs σ with rfl | rfl
  · refine (one_mul _).trans ((h.outgoing x θ).trans ?_)
    rw [Initial.SignedChart.argument_plus]
  · refine (congrArg (-1 * ·) (h.incoming x θ)).trans ?_
    rw [Initial.SignedChart.argument_minus,neg_neg,neg_one_mul]

/-- **Definition** `st:fm152-2:exterior-data`. Exterior data over `[0,S]` for a cap input, on a
given transported datum. Its slab is a smooth maximal vacuum normal product and its phases satisfy
`Tu_σ = -σ|∇u_σ|` with nonzero gradient. -/
structure ExteriorData (P : Preparation p) (D : CutoffInput p) (hs : D.d.η.toReal ≤ P.threshold)
    (Λ : ℝ) (T : TransportedDatum S) where
  one_le : 1 ≤ Λ
  limit : ∀ t ∈ Icc 0 S, Tendsto (fun x => T.slab.n (t,x)) (cocompact Space) (𝓝 1)
  lapse : ∀ t ∈ Icc 0 S, ∀ x, T.slab.n (t,x) ∈ Icc (1/2:ℝ) 1
  comparison : ∀ t ∈ Icc 0 S, ∀ x v : Space,
    Λ⁻¹ * ‖v‖^2 ≤ T.slab.h t x v v ∧ T.slab.h t x v v ≤ Λ * ‖v‖^2
  initial : CapValues P D hs T
  J : ℕ
  a : ℕ → ℝ
  δ : ℕ → ℝ
  a_nonneg : ∀ j, J ≤ j → 0 ≤ a j
  δ_nonneg : ∀ j, J ≤ j → 0 ≤ δ j
  summable : Summable fun j : ℕ => 2^(3*j) * a j ^ 2
  tendsto : Tendsto δ atTop (𝓝 0)
  zeroth : ∀ j, J ≤ j → ∀ t ∈ Icc 0 S, ∀ x ∈ annulus j, ∀ (σ : Sign) (θ : Sphere),
    ‖metricEntries T t x - entries (innerSL ℝ)‖ + ‖column T σ θ t x - σ.val • θ.val‖ ≤ δ j
  higher : ∀ j, J ≤ j → ∀ t ∈ Icc 0 S, ∀ x ∈ annulus j, ∀ (σ : Sign) (θ : Sphere),
    jets T σ θ t x 4 3 + curvatureLength T t x + curvatureGradient T t x ≤ a j

/-- The slice gradients of the phases have positive length. -/
theorem gradient_pos (T : TransportedDatum S) {t : ℝ} (ht : t ∈ Icc 0 S) (x : Space) (σ : Sign)
    (θ : Sphere) :
    0 < T.slab.length (t,x) (T.slab.grad (t,x) fun q => T.u σ (q.1,q.2,θ)) := by
  rw [T.grad_u ht,T.length_smul,TransportedDatum.sign_abs,one_mul,← T.b_inv ht]
  exact inv_pos.mpr (T.b_pos ht)

end Curvature.Strategy.Provisional
