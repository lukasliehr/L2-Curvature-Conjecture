import Curvature.Algebra.Components
import Curvature.Elliptic.WindowEnergy
import Curvature.Geometry.ComparableCoordinates
import Curvature.Optical.Lapse.Leaf.Hessian
import Curvature.Strategy.Framed.Setting
import Curvature.Strategy.NormalGraph.Collars

/-!
# Data for the qualitative estimates in the normal labels

Definition `st:fm180-5:jet-data`. A framed vacuum normal product `[0,S] × ℝ³` with `0 < S ≤ 1`,
comparable maximal leaves, a Coulomb frame, `1 - n(t)` in the homogeneous energy space and a collar
cover in the given labels. The fields are smooth by local extension at both caps. The labels are
transported by `nT = ∂_t`, and the leaves are complete by comparison with the Euclidean metric.

A potential is a triple of real matrix fields. Each entry is a weak solution of the Poisson
equation of the leaf in the homogeneous energy space, tested on real smooth functions of compact
support with the leaf volume.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Matrix Topology RealInnerProductSpace
noncomputable section

namespace Curvature.LowReference

open Bel (ChartPoint ChartSpace)
open Coulomb (Mat₃)
open Elliptic.WindowEnergy (Energy)
open Harmonic (X)
open Optical.NormalizedPhase.Product (cutClock)
open Optical.Lapse (Framed slab)
open Sobolev (Gradient HasWeakGradient axis classicalGradient)
open Strategy.NormalGraph (CollarCover columns metricArray)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A₄" => Optical.NormalizedPhase.Interval.model

/-! ### The homogeneous energy space of real arrays -/

section Homogeneous

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {f : X → V}

/-- The space `Ḣ¹ = {f ∈ L⁶ : Df ∈ L²}` of a real array, with the weak derivative. -/
def HomogeneousField (f : X → V) : Prop :=
  MemLp f 6 volume ∧ ∃ G : X → Gradient 3 V, HasWeakGradient ⊤ f G ∧ MemLp G 2 volume

theorem classical_gradient [CompleteSpace V] (hf : ContDiff ℝ 1 f) :
    HasWeakGradient ⊤ f (classicalGradient f) :=
  ⟨hf.continuous.locallyIntegrable.locallyIntegrableOn _, fun _ =>
    Sobolev.hasWeakDeriv_of_contDiffOn hf.contDiffOn _⟩

/-- A smooth field belongs to the space if its values and its gradient have finite norms. -/
theorem homogeneous_smooth [CompleteSpace V] (hf : ContDiff ℝ 1 f) :
    HomogeneousField f ↔ MemLp f 6 volume ∧ MemLp (classicalGradient f) 2 volume := by
  refine and_congr_right fun _ => ⟨fun ⟨G, hG, hm⟩ => ?_, fun h => ⟨_, classical_gradient hf, h⟩⟩
  have he := hG.unique (classical_gradient hf)
  rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at he
  exact hm.ae_eq he

variable [FiniteDimensional ℝ V]

/-- The space consists of the values of the complete energy space. -/
theorem homogeneous_iff :
    HomogeneousField f ↔ ∃ u : Elliptic.DotH1 ℝ V, u.value =ᵐ[volume] f := by
  constructor
  · rintro ⟨h, G, hG, hm⟩
    obtain ⟨u, hu, -⟩ := Sobolev.Homogeneous.exists_representative ℝ hG h hm
    exact ⟨u, hu⟩
  · rintro ⟨u, hu⟩
    refine ⟨(Lp.memLp u.value).ae_eq hu, u.gradient, ⟨?_, fun j => ?_⟩, Lp.memLp _⟩
    · exact (u.weak.1.congr (ae_restrict_of_ae hu))
    · exact (u.weak.2 j).congr (ae_restrict_of_ae hu) EventuallyEq.rfl

/-- The norm of the energy space is `‖Df‖₂` with the weak derivative. -/
theorem homogeneous_norm {u : Elliptic.DotH1 ℝ V} {G : X → Gradient 3 V}
    (hu : u.value =ᵐ[volume] f) (hG : HasWeakGradient ⊤ f G) :
    u.gradient =ᵐ[volume] G ∧ ‖u‖ = (eLpNorm G 2 volume).toReal := by
  have hw : HasWeakGradient ⊤ f u.gradient :=
    ⟨u.weak.1.congr (ae_restrict_of_ae hu), fun j =>
      (u.weak.2 j).congr (ae_restrict_of_ae hu) EventuallyEq.rfl⟩
  have he := hw.unique hG
  rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at he
  refine ⟨he, ?_⟩
  rw [← u.norm_gradient, Lp.norm_def, eLpNorm_congr_ae he]

end Homogeneous

/-! ### The coordinate arrays and the weak equation on a leaf -/

section Arrays

variable {S : ℝ} (B : Framed S)

/-- The matrix `X` whose columns are the components `X_i^p` in `e_i = X_i^p D_p`. -/
def frameArray (t : ℝ) (x : X) : Mat₃ := columns (fun a z => (B.e a.succ z).2) t x

theorem frameArray_apply (t : ℝ) (x : X) (p i : Fin 3) :
    frameArray B t x p i = (B.e i.succ (t,x)).2 p := rfl

/-- The operators `d = (e_i)` on scalar entries are `e_i = X_i^p D_p`. -/
theorem frame_derivative {ι : Type*} {U : ι → ChartPoint → ℝ} {j : ι}
    (hU : ContDiffOn ℝ ∞ (U j) (slab S)) {t : ℝ} (ht : t ∈ Icc 0 S) (x : X) (i : Fin 3) :
    B.d U (i,j) (t,x) =
      ∑ p, frameArray B t x p i * fderiv ℝ (fun y : X => U j (t,y)) x (axis p) := by
  have hz : (t,x) ∈ slab S := ⟨ht, mem_univ _⟩
  have he : B.e i.succ (t,x) = (0,(B.e i.succ (t,x)).2) := Prod.ext (B.spatial_time hz i) rfl
  have hd := congrFun (B.slice_dx hU ht) x
  have hv : (B.e i.succ (t,x)).2 = ∑ p, (B.e i.succ (t,x)).2 p • axis p := by
    ext q
    simp [axis, Pi.single_apply]
  calc B.d U (i,j) (t,x) = fderiv ℝ (fun y : X => U j (t,y)) x (B.e i.succ (t,x)).2 := by
        rw [hd, Optical.Lapse.Fields.d, he]
        rfl
    _ = _ := by
        conv_lhs => rw [hv]
        simp only [map_sum, map_smul, smul_eq_mul]
        rfl

/-- The matrices `(curl A)_i = ∑ ε_{ijl} e_j A_l` in mixed entries, with `ε₁₂₃ = 1`. -/
def curl (i : Fin 3) (z : ChartPoint) : Connection.Mat :=
  Matrix.of fun α β => ∑ j, ∑ l, WeylArray.epsilon i j l * B.d B.spatial (j,l,α,β) z

/-- The inverse metric `g^{pq} ξ_p η_q` on the coordinate covectors of a leaf. -/
def inversePairing (t : ℝ) (x : X) (ξ η : X) : ℝ :=
  ∑ p, ∑ q, (metricArray B t x)⁻¹ p q * ξ p * η q

/-- A weak solution of `-Δ_{g(t)} u = f` in `Ḣ¹`, tested on real smooth functions of compact
support with the volume of the leaf at time t. -/
def LeafPoisson (t : ℝ) (f u : X → ℝ) : Prop :=
  MemLp u 6 volume ∧ ∃ G : X → Gradient 3 ℝ, HasWeakGradient ⊤ u G ∧ MemLp G 2 volume ∧
    ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, inversePairing B t x (G x) (classicalGradient φ x) ∂B.leaf t =
        ∫ x, f x * φ x ∂B.leaf t

/-- A triple of real matrix fields whose entries are weak solutions of `-Δ_{g(t)} B_i =
(curl A)_i` in `Ḣ¹` at every time. -/
def IsPotential (P : Fin 3 → ChartPoint → Connection.Mat) : Prop :=
  ∀ t ∈ Icc 0 S, ∀ i α β,
    LeafPoisson B t (fun x => curl B i (t,x) α β) fun x => P i (t,x) α β

theorem leaf_integral {t : ℝ} (ht : t ∈ Icc 0 S) (w : X → ℝ) :
    ∫ x, w x ∂B.leaf t = ∫ x, B.density (t,x) * w x := by
  have hc : Continuous fun x : X => B.density (t,x) :=
    continuousOn_univ.mp (B.density_continuous.comp (by fun_prop) fun x _ => ⟨ht, mem_univ _⟩)
  rw [Optical.Lapse.Fields.leaf, integral_withDensity_eq_integral_toReal_smul
    hc.measurable.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  change (ENNReal.ofReal (B.density (t,x))).toReal • w x = _
  rw [ENNReal.toReal_ofReal (show 0 ≤ B.density (t,x) from Real.sqrt_nonneg _), smul_eq_mul]

theorem inverse_symm {t : ℝ} (ht : t ∈ Icc 0 S) (x : X) :
    ((metricArray B t x)⁻¹)ᵀ = (metricArray B t x)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv]
  congr 1
  ext p q
  exact B.symmetric (t,x) ⟨ht, mem_univ _⟩ _ _

/-- With the coefficient `q = ρ g⁻¹` the equation on the leaf is the one of the window energy. -/
theorem leafPoisson_iff {t : ℝ} (ht : t ∈ Icc 0 S) {f u : X → ℝ} :
    LeafPoisson B t f u ↔ ∃ w : Energy, w.value =ᵐ[volume] u ∧
      ∀ φ : Elliptic.Test ⊤, (∫ x, ⟪Elliptic.QuotientEnergy.act
        (fun y => B.density (t,y) • (metricArray B t y)⁻¹) w.gradient x,
          classicalGradient φ x⟫) = ∫ x, B.density (t,x) * f x * φ x := by
  have hp (G : X → Gradient 3 ℝ) (φ : X → ℝ) :
      (∫ x, inversePairing B t x (G x) (classicalGradient φ x) ∂B.leaf t) =
        ∫ x, ⟪Elliptic.QuotientEnergy.act
          (fun y => B.density (t,y) • (metricArray B t y)⁻¹) G x, classicalGradient φ x⟫ := by
    rw [leaf_integral B ht]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have hs (p q : Fin 3) : (metricArray B t x)⁻¹ q p = (metricArray B t x)⁻¹ p q :=
      congrFun (congrFun (inverse_symm B ht x) p) q
    simp only [inversePairing, Elliptic.QuotientEnergy.act, euclideanOperator_apply,
      PiLp.inner_apply, Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul,
      RCLike.inner_apply, conj_trivial, Fin.sum_univ_three, hs]
    ring
  have hr (φ : X → ℝ) : (∫ x, f x * φ x ∂B.leaf t) = ∫ x, B.density (t,x) * f x * φ x := by
    rw [leaf_integral B ht]
    simp only [mul_assoc]
  constructor
  · rintro ⟨h, G, hG, hm, he⟩
    obtain ⟨w, hw, hg⟩ := Sobolev.Homogeneous.exists_representative ℝ hG h hm
    refine ⟨w, hw, fun φ => ?_⟩
    rw [← hr, ← he φ φ.contDiff φ.hasCompactSupport, hp]
    refine integral_congr_ae ?_
    filter_upwards [hg] with x hx
    simp only [Elliptic.QuotientEnergy.act, hx]
  · rintro ⟨w, hw, he⟩
    have hG : HasWeakGradient ⊤ u w.gradient :=
      ⟨w.weak.1.congr (ae_restrict_of_ae hw), fun j =>
        (w.weak.2 j).congr (ae_restrict_of_ae hw) EventuallyEq.rfl⟩
    refine ⟨(Lp.memLp w.value).ae_eq hw, w.gradient, hG, Lp.memLp _, fun φ hφ hc => ?_⟩
    rw [hp, hr]
    exact he ⟨φ, hφ, hc, subset_univ _⟩

end Arrays

/-- **Definition** `st:fm180-5:jet-data`. The metric, the lapse and the adapted frame are fields of
`Framed`, smooth by local extension at both caps. The time interval has length at most one. -/
structure JetData (S Λ : ℝ) extends Framed S where
  time : S ≤ 1
  one : 1 ≤ Λ
  lapse : ∀ z ∈ slab S, n z ∈ Icc (1/2:ℝ) 1
  comparison : ∀ z ∈ slab S, ∀ v, Λ⁻¹ * ‖v‖^2 ≤ g z v v ∧ g z v v ≤ Λ * ‖v‖^2
  vacuum : toFramed.Vacuum
  maximal : toFramed.Maximal
  coulomb : toFramed.Coulomb
  energy : ∀ t ∈ Icc 0 S, HomogeneousField fun x : X => 1 - n (t,x)
  cover : CollarCover toFramed

namespace JetData

variable {S Λ : ℝ} (D : JetData S Λ)

/-- The spatial labels are transported by `nT = ∂_t`. -/
theorem transport {z : ChartPoint} (hz : z ∈ slab S) : D.n z • D.T z = (1,0) := by
  rw [Optical.Lapse.Fields.T, Prod.smul_mk, smul_zero, smul_eq_mul,
    mul_inv_cancel₀ (D.n_pos hz).ne']

theorem leaf_comparable {t : ℝ} (ht : t ∈ Icc 0 S) : MetricWeights.Comparable (D.leafMetric t) Λ :=
  fun x v => D.comparison (t,x) ⟨ht, mem_univ _⟩ v

/-- The leaves are complete. -/
theorem leaf_complete {t : ℝ} (ht : t ∈ Icc 0 S) : (D.leaf_riemannian ht).LengthComplete :=
  (ComparableCoordinates.complete (D.leaf_riemannian ht) D.one (D.leaf_comparable ht)).2.2.2.2

/-- The connection setting on the manifold `[0,S] × ℝ³`. -/
def setting : Connection.Setting A₄ D.field (cutClock D.times) := Framed.setting D.maximal

theorem setting_vacuum : D.setting.metric.Vacuum := Framed.setting_vacuum (hm := D.maximal) D.vacuum

theorem setting_coulomb : D.setting.Coulomb := Framed.setting_coulomb.mpr D.coulomb

/-- The rotation `q = (A₀)_rot`. -/
def rotation (z : ChartPoint) : Connection.Rotation := Connection.rot (D.A 0 z)

end JetData

end Curvature.LowReference
