import Curvature.Aggregation.SignedPrefix.Physical
import Curvature.Aggregation.SignedPrefix.SectionPlane
import Curvature.Dispersive.Rays.Regularity
import Curvature.Optical.Buffer.Angular.OrdinaryLengths

/-!
# Ordinary and differentiated face data of a signed prefix

Definition `st:fm136-4:face-input`. The constants `K_f` and `R_aff` are independent of the
comparison constant of the prefix. The phase starts at `x·ω` for `|x| > R_aff`, and the metric is
compared with constant `K_f` in the normal and in the transported labels. On every face the five
coefficients `χ, ζ, k_P, k₁, d`, their screen derivatives and their initial half norms have size
`K_f η`, as have the ray norms, the gradient of the lapse and the null derivatives of item (5). All
norms are extended. Tensors have metric square sums, lists the sum of the norms of their entries.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open Angular (Space Sphere)
open Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Buffer (OrdinaryLength ordinaryLength)
open Optical.PhaseSlab (cartesianLength slabMatrix)
open TransportCap (Compared Plane RayChart)

/-! ### The coefficients of item (2) -/

/-- The five coefficients `χ, ζ, k_P, k₁, d` of item (2). -/
inductive CutField
  | chi | zeta | kP | k₁ | d

namespace CutField

/-- The number of screen slots. -/
def rank : CutField → ℕ
  | chi => 2
  | zeta => 1
  | kP => 2
  | k₁ => 1
  | d => 0

/-- The coefficient as a screen tensor on the slab. Here `χ = g(D_·L,·)|_{TP×TP}`,
`ζ = k₁ + d_P log b`, `k_P = k|_{TP×TP}`, `k₁ = k(N,·)|_{TP}` and `d = k(N,N) - N(log n)`. -/
def tensor {J : Time.Domain} {D : NormalSlab J Space Space} (P : SpherePhase D) (θ : Sphere) :
    (F : CutField) → ℝ × Space → (ℝ × Space) [×F.rank]→L[ℝ] ℝ
  | chi => fun q => two (P.jet q θ).chi
  | zeta => fun q => one (P.jet q θ).zeta
  | kP => fun q => two (P.jet q θ).eta
  | k₁ => fun q => one (P.jet q θ).kappa
  | d => fun q => Dispersive.Rays.scalar (ℝ × Space) (P.jet q θ).d

end CutField

/-! ### Coordinate arrays of item (4) -/

/-- The Euclidean length of the array `∂_k g_{ij}` of the Cartesian entries of the slice metric. -/
def metricSlope {J : Time.Domain} (D : NormalSlab J Space Space) (x : ℝ × Space) : ℝ :=
  √(∑ k : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
    (fderiv ℝ (fun y => slabMatrix D (x.1,y) i j) x.2 (EuclideanSpace.single k 1)) ^ 2)

/-- The coordinate `C²` norm, the sum over the orders `0,1,2` of the suprema of the Euclidean
lengths of the derivative arrays. -/
def coordinateC2 (f : Space → ℝ) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range 3, ⨆ x, ENNReal.ofReal (cartesianLength (iteratedFDeriv ℝ j f x))

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A}

/-- The output cutoff is fixed before the prefix, and so is a bound of its coordinate `C²` norm. -/
theorem PrefixChoices.exists_C2_bound (C : PrefixChoices p) :
    ∃ B : ℝ, 1 ≤ B ∧ coordinateC2 C.χ₀ ≤ ENNReal.ofReal B := by
  have hb (j : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, cartesianLength (iteratedFDeriv ℝ j C.χ₀ x) ≤ B := by
    obtain ⟨B,hB⟩ := (C.compact.iteratedFDeriv (𝕜 := ℝ) j).exists_bound_of_continuous
      (C.smooth.continuous_iteratedFDeriv (by exact_mod_cast le_top))
    have h0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
    refine ⟨√(∑ _a : Fin j → Fin 3, B ^ 2),Real.sqrt_nonneg _,fun x => ?_⟩
    rw [cartesianLength,frameLength_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun a _ => sq_le_sq' ?_ ?_)
    all_goals
      have h1 := (iteratedFDeriv ℝ j C.χ₀ x).le_opNorm
        ((fun i : Fin 3 => (EuclideanSpace.single i 1 : Space)) ∘ a)
      simp only [Function.comp_apply,PiLp.norm_single,norm_one,Finset.prod_const_one,
        mul_one] at h1
      have h2 := abs_le.mp (h1.trans (hB x))
      first | exact h2.1 | exact h2.2
  choose B h0 hB using hb
  refine ⟨1 + ∑ j ∈ Finset.range 3, B j,
    le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => h0 j),?_⟩
  refine (Finset.sum_le_sum fun j _ => iSup_le fun x =>
    ENNReal.ofReal_le_ofReal (hB j x)).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => h0 j]
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left zero_le_one)

namespace SignedPrefix

variable {C : PrefixChoices p} {S η : ℝ} (X : SignedPrefix C S η)

/-! ### Norms on the faces -/

/-- The `L²(dt dA_t)` norm on the face `H_{v,θ}`. -/
def faceNorm (v : ℝ) (θ : Sphere) (F : ℝ × Space → ℝ) : ℝ≥0∞ := eLpNorm F 2 (X.faceMeasure v θ)

/-- The norm `‖F(0)‖_{H^{1/2}(P₀)}` of the classical cap value on `P₀ = P_{0,v,θ}`. -/
def capHalf (v : ℝ) (θ : Sphere) {r : ℕ} (F : ℝ × Space → (ℝ × Space) [×r]→L[ℝ] ℝ) : ℝ≥0∞ :=
  sectionHalf (X.charts.chart θ).toSliceChart C.one_le_K
    (J := X.time) (t := 0) ⟨le_rfl,X.datum.pos.le⟩ v F

/-- The left side `‖F‖_{L²(H)} + ‖∇_P F‖_{L²(H)} + ‖∇^P_L F‖_{L²(H)} + ‖F(0)‖_{H^{1/2}(P₀)}` of
item (2). -/
def firstNorm (F : CutField) (v : ℝ) (θ : Sphere) : ℝ≥0∞ :=
  X.faceNorm v θ (fun q => X.phase.size q θ (F.tensor X.phase θ q)) +
    X.faceNorm v θ (fun q => X.phase.size q θ (X.phase.nabla θ (F.tensor X.phase θ) q)) +
    X.faceNorm v θ
      (fun q => X.phase.size q θ (X.phase.DP θ (F.tensor X.phase θ) q (X.L q θ))) +
    X.capHalf v θ (F.tensor X.phase θ)

/-- The norm `S(F) = ‖F‖_{L²_y L^∞_t}` in the transported labels of the face, for the length of
one of the ordinary fields. -/
def rayS (v : ℝ) (θ : Sphere) (m : OrdinaryLength) : ℝ≥0∞ :=
  (X.charts.chart θ).faceR v (ordinaryLength X.phase θ m)

/-- The norm `Q(F) = ‖F‖_{L^∞_y L²_t}` in the transported labels of the face. -/
def rayQ (v : ℝ) (θ : Sphere) (m : OrdinaryLength) : ℝ≥0∞ :=
  (X.charts.chart θ).faceQ v (ordinaryLength X.phase θ m)

/-- The length `|∇n|` of the slice gradient of the lapse. -/
def lapseSlope (x : ℝ × Space) : ℝ := X.opticalSlab.gradLength X.datum.slab.n x

/-- The length `|∇N|` of the full slice derivative of the normal. -/
def normalSlope (x : ℝ × Space) (θ : Sphere) : ℝ :=
  Optical.PhaseSlab.size X.datum.slab x (two (X.normalGrad x θ))

/-- The derivative `Lν₀` of `ν₀ = k(N,N) + N(log n)`. -/
def nuRate (θ : Sphere) (x : ℝ × Space) : ℝ :=
  diff X.time (fun q => (X.phase.jet q θ).nu) x (X.L x θ)

/-! ### The definition -/

/-- **Definition** `st:fm136-4:face-input`. The ordinary and differentiated cut-source data of a
signed prefix with the constants `K_f` and `R_aff`. The bounds are required for every angle and
every real level. The transported chart is used on the entire face. -/
structure FaceInput (X : SignedPrefix C S η) (Kf Raff : ℝ) : Prop where
  one_le : 1 ≤ Kf
  one_le_aff : 1 ≤ Raff
  affine : ∀ (x : Space) (θ : Sphere), Raff < ‖x‖ →
    X.phase.u (0,x,θ) = ⟪x,(θ : Space)⟫_ℝ
  /-- The metric in the normal labels. -/
  compared : Compared X.datum.slab Kf
  /-- The metric in the transported labels `(v,y)`. -/
  label : ∀ θ, ∀ t ∈ Icc 0 S, ∀ z w : ℝ × Plane, let a := X.charts.chart θ
    Kf⁻¹ * (w.1 ^ 2 + ‖w.2‖ ^ 2) ≤
        X.datum.slab.slice (t,a.x t z) (fderiv ℝ (a.x t) z w) (fderiv ℝ (a.x t) z w) ∧
      X.datum.slab.slice (t,a.x t z) (fderiv ℝ (a.x t) z w) (fderiv ℝ (a.x t) z w) ≤
        Kf * (w.1 ^ 2 + ‖w.2‖ ^ 2)
  /-- Item (2). -/
  first : ∀ (F : CutField) (v : ℝ) (θ : Sphere), X.firstNorm F v θ ≤ ENNReal.ofReal (Kf * η)
  rays : ∀ (v : ℝ) (θ : Sphere), X.rayS v θ .chi + X.rayS v θ .Btau + X.rayS v θ .dPtau +
    X.rayS v θ .Lb + X.rayS v θ .Bb + X.rayS v θ .dPb ≤ ENNReal.ofReal (Kf * η)
  lapse : ∀ (v : ℝ) (θ : Sphere),
    (⨆ x ∈ Icc (0:ℝ) S ×ˢ (univ : Set Space), ‖X.lapseSlope x‖ₑ) +
      ⨆ t ∈ Icc 0 S, eLpNorm (fun x => X.lapseSlope (t,x)) 2 (X.area t v θ) ≤
        ENNReal.ofReal (Kf * η)
  /-- Item (3). -/
  traces : ∀ (v : ℝ) (θ : Sphere),
    X.rayQ v θ .chi + X.rayQ v θ .d ≤ ENNReal.ofReal (Kf * η)
  /-- Item (4). -/
  region : ∀ t ∈ Icc 0 S, ∀ x : Space, C.R ≤ ‖x‖ → ‖x‖ ≤ 2 * C.R → ∀ θ,
    metricSlope X.datum.slab (t,x) + X.normalSlope (t,x) θ ≤ Kf
  cutoff : coordinateC2 C.χ₀ ≤ ENNReal.ofReal Kf
  /-- Item (5). -/
  curvature : ∀ (v : ℝ) (θ : Sphere), X.faceNorm v θ (X.nuRate θ) +
    X.faceNorm v θ (fun q => X.phase.rho q θ) +
    X.faceNorm v θ (ordinaryLength X.phase θ .BchiHat) + X.rayS v θ .Btau ≤
      ENNReal.ofReal (Kf * η)

namespace FaceInput

variable {X} {Kf Raff : ℝ} (h : X.FaceInput Kf Raff)
include h

theorem pos : 0 < Kf := zero_lt_one.trans_le h.one_le

/-- The transported chart with the comparison constant `K_f`. -/
def chart (θ : Sphere) : RayChart X.datum.slab (X.phase.phase θ) Kf :=
  { X.charts.chart θ with label := h.label θ }

/-- The chart has the labels of the prefix, so the norms of a face are the same. -/
theorem chart_eq (θ : Sphere) : (h.chart θ).x = (X.charts.chart θ).x ∧
    (h.chart θ).y = (X.charts.chart θ).y ∧
    ∀ (v : ℝ) (F : ℝ × Space → ℝ), (h.chart θ).faceR v F = (X.charts.chart θ).faceR v F ∧
      (h.chart θ).faceQ v F = (X.charts.chart θ).faceQ v F :=
  ⟨rfl,rfl,fun _ _ => ⟨rfl,rfl⟩⟩

/-- **Item (1).** In the transported labels `dA_t = √det γ_t dy` with a density between `K_f⁻¹` and
`K_f`, by restriction of the metric comparison to the two plane slots. -/
theorem density {t : ℝ} (ht : t ∈ Icc 0 S) (v : ℝ) (θ : Sphere) :
    let a := h.chart θ
    X.area t v θ = ((volume : Measure Plane).withDensity fun y =>
      ENNReal.ofReal (a.areaDensity t (v,y))).map (fun y => a.x t (v,y)) ∧
    ∀ y, Kf⁻¹ ≤ a.areaDensity t (v,y) ∧ a.areaDensity t (v,y) ≤ Kf :=
  ⟨(X.area_density ht v θ).1,fun y => (h.chart θ).areaDensity_bounds h.one_le ht (v,y)⟩

/-- The initial half norm is the one of the chart with the constant `K_f`. -/
theorem capHalf_eq (v : ℝ) (θ : Sphere) {r : ℕ}
    (F : ℝ × Space → (ℝ × Space) [×r]→L[ℝ] ℝ) :
    X.capHalf v θ F = sectionHalf (h.chart θ).toSliceChart h.one_le
      (J := X.time) (t := 0) ⟨le_rfl,X.datum.pos.le⟩ v F :=
  (sectionHalf_eq (X.charts.chart θ).toSliceChart C.one_le_K (J := X.time) (t := 0)
    ⟨le_rfl,X.datum.pos.le⟩ v (P := sectionPlane (h.chart θ).toSliceChart h.one_le
      (J := X.time) (t := 0) ⟨le_rfl,X.datum.pos.le⟩ v) rfl F).symm

/-- Larger constants are allowed. -/
theorem mono {K' R' : ℝ} (hK : Kf ≤ K') (hR : Raff ≤ R') : X.FaceInput K' R' := by
  have h0 := X.size.1.le
  have hi : K'⁻¹ ≤ Kf⁻¹ := inv_anti₀ h.pos hK
  have he : ENNReal.ofReal (Kf * η) ≤ ENNReal.ofReal (K' * η) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hK h0)
  exact {
    one_le := h.one_le.trans hK
    one_le_aff := h.one_le_aff.trans hR
    affine := fun x θ hx => h.affine x θ (hR.trans_lt hx)
    compared := fun q hq w => ⟨(mul_le_mul_of_nonneg_right hi (by positivity)).trans
      (h.compared q hq w).1,(h.compared q hq w).2.trans
        (mul_le_mul_of_nonneg_right hK (by positivity))⟩
    label := fun θ t ht z w => ⟨(mul_le_mul_of_nonneg_right hi (by positivity)).trans
      (h.label θ t ht z w).1,(h.label θ t ht z w).2.trans
        (mul_le_mul_of_nonneg_right hK (by positivity))⟩
    first := fun F v θ => (h.first F v θ).trans he
    rays := fun v θ => (h.rays v θ).trans he
    lapse := fun v θ => (h.lapse v θ).trans he
    traces := fun v θ => (h.traces v θ).trans he
    region := fun t ht x h1 h2 θ => (h.region t ht x h1 h2 θ).trans hK
    cutoff := h.cutoff.trans (ENNReal.ofReal_le_ofReal hK)
    curvature := fun v θ => (h.curvature v θ).trans he }

end FaceInput

end SignedPrefix

end Curvature.Aggregation
