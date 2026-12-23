import Curvature.Aggregation.CapInputs.ScalarPair
import Curvature.Dispersive.Rays.Regularity
import Curvature.Optical.Buffer.Angular.OrdinaryLengths
import Curvature.Optical.HessianProjection.Torsion

/-!
# The geometric fields on a charted slab

The fields of Definition `st:fm144-1:geometry-cap-input` as covariant tensors on the slices, with
zero extension of the screen tensors. Lengths are metric square sums. Tensors at two angles are
compared in the common slice metric, each with its own projection. In an orthonormal frame which
does not depend on the angle the lengths are the Euclidean lengths of the component arrays.
-/

open Filter Set MeasureTheory Metric
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.Aggregation.CapInputs

open Angular (Space Sphere)
open Chart (Form)
open Dispersive.Rays (scalar)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Buffer (ordinaryLength)
open Optical.NormalData (Event)
open TransportCap (SliceFrame tensorLength)

/-- The undifferentiated fields `τ, χ, d, ζ, α, k, k₁`. -/
inductive CapField
  | tau | chi | d | zeta | alpha | k | k₁

/-- The number of slots. -/
def CapField.rank : CapField → ℕ
  | tau => 0
  | chi => 2
  | d => 0
  | zeta => 1
  | alpha => 1
  | k => 2
  | k₁ => 1

/-- The differentiated fields `Nτ, d_Pτ, ∇_Pχ, ∇_Pζ, d_P(k(N,N))`. -/
inductive SlopeField
  | Ntau | dPtau | nablaChi | nablaZeta | dPk

namespace ChartedSlab

variable {S Kg : ℝ} (G : ChartedSlab S Kg)

/-- The fields as covariant spatial tensors, with zero extension of the screen tensors `χ`, `ζ` and
`k₁ = k(N,·)|_{TP}`. The vector `α = ∇_N N` is lowered with the slice metric, and
`d = k(N,N) - N(log n)`. -/
def tensor : (C : CapField) → Event → Sphere → Space [×C.rank]→L[ℝ] ℝ
  | .tau, q, θ => scalar Space (PhaseSlab.tau G.phase q θ)
  | .chi, q, θ => two (Canonical.chi G.phase q θ)
  | .d, q, θ => scalar Space (G.phase.jet q θ).d
  | .zeta, q, θ => one (Canonical.zeta G.phase q θ)
  | .alpha, q, θ => one (G.slab.slice q (Canonical.alpha G.phase q θ))
  | .k, q, _ => two (G.slab.k q)
  | .k₁, q, θ => one (Canonical.k₁ G.phase q θ)

/-- The metric length of a field. -/
def size (C : CapField) (q : Event) (θ : Sphere) : ℝ := Canonical.len G.slab q (G.tensor C q θ)

/-- The metric length of the difference of a field at two angles. -/
def increment (C : CapField) (q : Event) (θ θ' : Sphere) : ℝ :=
  Canonical.len G.slab q (G.tensor C q θ - G.tensor C q θ')

/-- The normal derivative `Nf` of a function on the slab. -/
def normalD (θ : Sphere) (f : Event → ℝ) (q : Event) : ℝ :=
  diff (Time.Domain.closedInterval G.pos) f q ((0:ℝ),G.N q θ)

/-- The lengths of the differentiated fields. The covariant derivatives are the intrinsic ones of
the sections, with only screen slots. -/
def slope : SlopeField → Event → Sphere → ℝ
  | .Ntau, q, θ => |G.normalD θ (fun q => PhaseSlab.tau G.phase q θ) q|
  | .dPtau, q, θ => G.gradP θ (fun q => PhaseSlab.tau G.phase q θ) q
  | .nablaChi, q, θ => G.phase.size q θ (G.phase.nabla θ (fun q => two (G.phase.jet q θ).chi) q)
  | .nablaZeta, q, θ => G.phase.size q θ (G.phase.nabla θ (fun q => one (G.phase.jet q θ).zeta) q)
  | .dPk, q, θ => G.gradP θ (fun q => G.slab.k q (G.N q θ) (G.N q θ)) q

/-- The length of the ray derivative `D_t^scr χ`, the derivative along `nL` projected in the screen
slots. -/
def rayChi (q : Event) (θ : Sphere) : ℝ := G.phase.size q θ
  (G.phase.DP θ (fun q => two (G.phase.jet q θ).chi) q (G.slab.n q • G.phase.L q θ))

/-- The length of `𝔞 = ∇ log n`. -/
def lapseSlope (q : Event) : ℝ := G.slab.length q (Canonical.logGrad G.slab q)

/-! ### Lengths -/

theorem size_nonneg (C : CapField) (q : Event) (θ : Sphere) : 0 ≤ G.size C q θ :=
  Canonical.len_nonneg _

theorem increment_nonneg (C : CapField) (q : Event) (θ θ' : Sphere) : 0 ≤ G.increment C q θ θ' :=
  Canonical.len_nonneg _

section Slab

variable {q : Event} (hq : q.1 ∈ Icc 0 S)
include hq

theorem len_scalar (c : ℝ) : Canonical.len G.slab q (scalar Space c) = |c| := by
  rw [Canonical.len_frame (D := G.slab) hq (Canonical.sliceBasis_ortho (D := G.slab) hq),
    Fintype.sum_unique,Real.sqrt_sq_eq_abs,abs_norm,Real.norm_eq_abs]
  rfl

theorem size_tau (θ : Sphere) : G.size .tau q θ = |PhaseSlab.tau G.phase q θ| := by
  rw [size,tensor]
  exact G.len_scalar hq _

theorem size_d (θ : Sphere) : G.size .d q θ = |(G.phase.jet q θ).d| := by
  rw [size,tensor]
  exact G.len_scalar hq _

theorem size_chi (θ : Sphere) :
    G.size .chi q θ = tensorLength G.slab q (TransportCap.chiSlots G.phase q θ) := by
  rw [size,tensor,TransportCap.chiSlots,Canonical.length_spatial (D := G.slab) hq]
  rfl

theorem size_zeta (θ : Sphere) : G.size .zeta q θ =
    G.slab.length q (Canonical.raise G.slab q (Canonical.zeta G.phase q θ)) := by
  rw [size,tensor]
  exact (Canonical.raise_length (D := G.slab) hq _).symm

theorem size_alpha (θ : Sphere) :
    G.size .alpha q θ = G.slab.length q (Canonical.alpha G.phase q θ) := by
  rw [size,tensor]
  exact Canonical.len_lower (D := G.slab) hq _

theorem size_k₁ (θ : Sphere) : G.size .k₁ q θ =
    G.slab.length q (Canonical.raise G.slab q (Canonical.k₁ G.phase q θ)) := by
  rw [size,tensor]
  exact (Canonical.raise_length (D := G.slab) hq _).symm

/-! ### Differences at two angles -/

theorem increment_tau (θ θ' : Sphere) :
    G.increment .tau q θ θ' = |PhaseSlab.tau G.phase q θ - PhaseSlab.tau G.phase q θ'| := by
  rw [increment,tensor]
  exact G.len_scalar hq (PhaseSlab.tau G.phase q θ - PhaseSlab.tau G.phase q θ')

theorem increment_d (θ θ' : Sphere) :
    G.increment .d q θ θ' = |(G.phase.jet q θ).d - (G.phase.jet q θ').d| := by
  rw [increment,tensor]
  exact G.len_scalar hq ((G.phase.jet q θ).d - (G.phase.jet q θ').d)

theorem increment_chi (θ θ' : Sphere) : G.increment .chi q θ θ' = tensorLength G.slab q
    (TransportCap.chiSlots G.phase q θ - TransportCap.chiSlots G.phase q θ') := by
  rw [increment,tensor,TransportCap.chiSlots,TransportCap.chiSlots,← TransportCap.spatial_sub,
    Canonical.length_spatial (D := G.slab) hq]
  rfl

theorem increment_zeta (θ θ' : Sphere) : G.increment .zeta q θ θ' = G.slab.length q
    (Canonical.raise G.slab q (Canonical.zeta G.phase q θ - Canonical.zeta G.phase q θ')) := by
  rw [increment,tensor,Canonical.raise_length (D := G.slab) hq]
  exact congrArg (Canonical.len G.slab q) (ContinuousMultilinearMap.ext fun _ => rfl)

/-! ### Agreement with the ordinary face lists -/

/-- A tensor in the screen slots has the same length in two orthonormal screen vectors. -/
theorem size_pull {r : ℕ} (θ : Sphere) {F : Event [×r]→L[ℝ] ℝ}
    (hF : AngularGeometry.pull (G.phase.proj q θ) F = F) :
    G.phase.size q θ F = Canonical.len G.slab q (Canonical.spatialSlots F) :=
  Canonical.size_screen G.phase hq (mem_univ θ) hF

theorem ordinary_tau (θ : Sphere) : ordinaryLength G.phase θ .tau q = G.size .tau q θ :=
  (G.size_tau hq θ).symm

theorem ordinary_d (θ : Sphere) : ordinaryLength G.phase θ .d q = G.size .d q θ :=
  (G.size_d hq θ).symm

theorem ordinary_chi (θ : Sphere) : ordinaryLength G.phase θ .chi q = G.size .chi q θ := by
  have hl := G.phase.laws hq (mem_univ θ)
  rw [size,tensor,ordinaryLength]
  refine G.size_pull hq θ (ContinuousMultilinearMap.ext fun m => ?_)
  change (G.phase.jet q θ).chi ((G.phase.jet q θ).proj (m 0)) ((G.phase.jet q θ).proj (m 1)) =
    (G.phase.jet q θ).chi (m 0) (m 1)
  rw [hl.chi_proj_left,hl.chi_proj_right]

theorem ordinary_zeta (θ : Sphere) : ordinaryLength G.phase θ .zeta q = G.size .zeta q θ := by
  have hl := G.phase.laws hq (mem_univ θ)
  rw [size,tensor,ordinaryLength]
  exact G.size_pull hq θ (ContinuousMultilinearMap.ext fun m => hl.zeta_proj _)

theorem ordinary_k₁ (θ : Sphere) : ordinaryLength G.phase θ .kappa q = G.size .k₁ q θ := by
  have hl := G.phase.laws hq (mem_univ θ)
  rw [size,tensor,ordinaryLength]
  refine (G.size_pull hq θ (ContinuousMultilinearMap.ext fun m => hl.kappa_proj _)).trans ?_
  refine congrArg (Canonical.len G.slab q) (ContinuousMultilinearMap.ext fun m => ?_)
  change (G.phase.jet q θ).k (G.phase.N q θ) (G.phase.proj q θ (0,m 0)) = _
  rw [PhaseSlab.proj_slice]
  rfl

theorem ordinary_k (θ : Sphere) : ordinaryLength G.phase θ .k q = G.size .k q θ := by
  rw [size,tensor,ordinaryLength]
  refine Canonical.size_slice (D := G.slab) hq fun m i hi => ?_
  change G.slab.k q (m 0).2 (m 1).2 = 0
  have hT : (m i).2 = 0 := by rw [hi]; rfl
  fin_cases i
  · rw [show (m 0).2 = 0 from hT,map_zero]
    rfl
  · rw [show (m 1).2 = 0 from hT,map_zero]

omit hq in
theorem ordinary_acc (θ : Sphere) : ordinaryLength G.phase θ .acc q = G.lapseSlope q := rfl

/-- The length of `d_P f` in two orthonormal screen vectors. -/
theorem size_gradP (θ : Sphere) (f : Event → ℝ) :
    G.phase.size q θ (one (G.phase.gradP θ f q)) = G.gradP θ f q := by
  have hl := G.phase.laws hq (mem_univ θ)
  refine (G.size_pull hq θ (ContinuousMultilinearMap.ext fun m => ?_)).trans ?_
  · exact congrArg (diff (Time.Domain.closedInterval G.pos) f q) (hl.proj_proj (m 0))
  · refine congrArg (Canonical.len G.slab q) (ContinuousMultilinearMap.ext fun m => ?_)
    change diff _ _ q (G.phase.proj q θ (0,m 0)) = _
    rw [PhaseSlab.proj_slice]
    rfl

theorem ordinary_dPtau (θ : Sphere) :
    ordinaryLength G.phase θ .dPtau q = G.slope .dPtau q θ := G.size_gradP hq θ _

omit hq in
theorem ordinary_nabla (θ : Sphere) :
    ordinaryLength G.phase θ .nablaChi q = G.slope .nablaChi q θ ∧
      ordinaryLength G.phase θ .nablaZeta q = G.slope .nablaZeta q θ := ⟨rfl,rfl⟩

/-- The ray derivative along `nL` is `n` times the one along `L`. -/
theorem ordinary_ray (θ : Sphere) :
    G.rayChi q θ = G.slab.n q * ordinaryLength G.phase θ .Lchi q := by
  have h : G.phase.DP θ (fun q => two (G.phase.jet q θ).chi) q (G.slab.n q • G.phase.L q θ) =
      G.slab.n q • G.phase.DP θ (fun q => two (G.phase.jet q θ).chi) q (G.phase.L q θ) := by
    ext m
    simp only [PositivePhase.DP,pull_apply,map_smul,smul_apply]
  rw [rayChi,h,G.phase.size_smul,abs_of_pos (G.slab.positive q.1 hq q.2)]
  rfl

/-! ### Components in a common frame -/

/-- The components of a field in a frame of the slices. -/
def array (e : SliceFrame G.slab) (C : CapField) (q : Event) (θ : Sphere) :
    EuclideanSpace ℂ (Fin C.rank → Fin 3) :=
  WithLp.toLp 2 fun I => (G.tensor C q θ fun i => e.basis q (I i) : ℂ)

/-- In a common orthonormal frame the lengths are Euclidean lengths of components. -/
theorem array_norm (e : SliceFrame G.slab) (C : CapField) (θ θ' : Sphere) :
    ‖G.array e C q θ‖ = G.size C q θ ∧
    ‖G.array e C q θ - G.array e C q θ'‖ = G.increment C q θ θ' := by
  have h := fun B : Space [×C.rank]→L[ℝ] ℝ =>
    Canonical.len_frame (D := G.slab) hq (e.ortho q hq) B
  constructor
  · rw [size,h,EuclideanSpace.norm_eq]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun I _ => ?_)
    exact congrArg (· ^ 2) (Complex.norm_real _)
  · rw [increment,h,EuclideanSpace.norm_eq]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun I _ => ?_)
    refine congrArg (· ^ 2) ?_
    change ‖((_ : ℝ) : ℂ) - ((_ : ℝ) : ℂ)‖ = _
    rw [← Complex.ofReal_sub,Complex.norm_real]
    rfl

end Slab

end ChartedSlab

end Curvature.Aggregation.CapInputs
