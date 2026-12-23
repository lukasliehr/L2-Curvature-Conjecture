import Curvature.Strategy.Provisional.Ordinary.SharpBounds
import Curvature.Strategy.Provisional.Sharp.Cap
import Curvature.Strategy.Provisional.Sharp.Frames
import Curvature.Strategy.Provisional.Sharp.Lapse
import Curvature.Strategy.Provisional.Sharp.Paths
import Curvature.Strategy.Provisional.Sharp.Rows

/-!
# Inputs for the sharp theorem in the graph labels

Lemma `st:fd152-2:sharp`. The normal product, the phases and the graph charts of prefix inputs give
the prefix of `st:fd112-2:prefix` at `(K_sh,h,η)`, for every Fourier cutoff and for the heat
profiles of the cap bounds. The branch of the prefix with sign σ and angle ω is the graph branch of
the labels. The frame of every planar setting on a graph face is the parallel frame of that
branch. No smallness is assumed.
-/

open Filter Function MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum)
open Heat (Profiles)
open Initial.Annulus (CutoffInput Parameters)
open Optical
open Optical.NormalData (Event Sign)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

/-- The constant `K_sh = 1 + Λ + D + K_f + 3C + (√(2D)+1)C_o + 16 + 2C_ℓ`. -/
def sharpCost (Λ D K C C_o C_ℓ : ℝ) : ℝ :=
  1 + Λ + D + K + 3*C + (√(2*D)+1)*C_o + 16 + 2*C_ℓ

theorem sharpCost_bounds {Λ D K C C_o C_ℓ : ℝ} (hΛ : 1 ≤ Λ) (hD : 1 ≤ D) (hK : 1 ≤ K)
    (hC : 1 ≤ C) (ho : 1 ≤ C_o) (hℓ : 1 ≤ C_ℓ) :
    1 ≤ sharpCost Λ D K C C_o C_ℓ ∧ max D Λ ≤ sharpCost Λ D K C C_o C_ℓ ∧
      K ≤ sharpCost Λ D K C C_o C_ℓ ∧ C ≤ sharpCost Λ D K C C_o C_ℓ ∧
      √(2*D)*C_o ≤ sharpCost Λ D K C C_o C_ℓ ∧ C_o ≤ sharpCost Λ D K C C_o C_ℓ ∧
      16 ≤ sharpCost Λ D K C C_o C_ℓ ∧ 2*C_ℓ ≤ sharpCost Λ D K C C_o C_ℓ := by
  have h : 0 ≤ √(2*D)*C_o := by positivity
  unfold sharpCost
  rw [add_mul,one_mul]
  exact ⟨by linarith,max_le (by linarith) (by linarith),by linarith,by linarith,by linarith,
    by linarith,by linarith,by linarith⟩

variable {S Λ D d : ℝ}

/-- The hypotheses of `st:fd152-2:sharp` on a provisional product with labels: comparison D, cap
bounds with `(a,C)`, ordinary bounds with `C_o` at the size η, lapse bounds with `C_ℓ` at the size
m, the curvature flux `16m`, the first broad row with the size r and the paths in the bases of the
labels, for `0 ≤ m ≤ η ≤ 1`, `a ≤ η` and `0 ≤ r ≤ 1`. -/
structure PrefixLabels.SharpInputs {G : Geometry S d} {h : UniformDatum G.transported Λ}
    {o : G.transported.slab.Oriented} (L : PrefixLabels h o) (p : Profiles)
    (D C C_o C_ℓ a m η r : ℝ) : Prop where
  small : m ∈ Icc 0 η
  size : η ≤ 1
  input : a ≤ η
  ray : r ∈ Icc 0 1
  comparison : L.Comparison D
  cap : CapBounds L.toLabelCharts p a C
  ordinary : OrdinaryBounds L C_o η
  lapse : LapseBounds G C_ℓ m
  flux : ∀ (σ : Sign) (θ : Sphere) (c : ℝ),
    fluxRow G.transported o σ θ c S ≤ ENNReal.ofReal (16*m)
  rays : ∀ (σ : Sign) (θ : Sphere) (c : ℝ), rayRow G.transported σ θ c S ≤ ENNReal.ofReal r
  paths : L.Paths

namespace PrefixLabels.SharpInputs

variable {G : Geometry S d} {h : UniformDatum G.transported Λ}
  {o : G.transported.slab.Oriented} {L : PrefixLabels h o} {p : Profiles}
  {C C_o C_ℓ a m η r K : ℝ} (I : L.SharpInputs p D C C_o C_ℓ a m η r) (hK : 1 ≤ K)
include I hK

theorem cost_bounds : 1 ≤ sharpCost Λ D K C C_o C_ℓ ∧ max D Λ ≤ sharpCost Λ D K C C_o C_ℓ ∧
      K ≤ sharpCost Λ D K C C_o C_ℓ ∧ C ≤ sharpCost Λ D K C C_o C_ℓ ∧
      √(2*D)*C_o ≤ sharpCost Λ D K C C_o C_ℓ ∧ C_o ≤ sharpCost Λ D K C C_o C_ℓ ∧
      16 ≤ sharpCost Λ D K C C_o C_ℓ ∧ 2*C_ℓ ≤ sharpCost Λ D K C C_o C_ℓ :=
  sharpCost_bounds h.one I.comparison.one hK I.cap.one_le I.ordinary.one I.lapse.one

variable (σ : Sign) (θ : Sphere) (c : ℝ)

/-- All rows of the prefix except the cap rows, on the level c of the graph branch. -/
theorem graph_bounds : (L.branch I.comparison σ θ).GraphBounds c (sharpCost Λ D K C C_o C_ℓ)
    r η := by
  obtain ⟨-,-,-,-,h₂,h₁,h₃,h₄⟩ := I.cost_bounds hK
  have hη : 0 ≤ η := I.small.1.trans I.small.2
  have hs {k : ℕ} {F : SlotField k} {B : Sharp.Frame.SlabField 0 k}
      (hF : (G.transported.phase σ).ScreenTensor θ F)
      (hB : EqOn B ((L.graphChart σ θ).planeField c F) (ClosedData.cylinder 0 S R₂))
      (hE : faceEnergy G.transported σ θ c S F ≤ sevenEnergies G.transported σ θ c S) :
      ((L.branch I.comparison σ θ).chart c).E₁ B ≤
        ENNReal.ofReal (sharpCost Λ D K C C_o C_ℓ * η) := by
    refine (L.branch_energy I.comparison σ θ c hF hB).trans ?_
    refine (mul_le_mul_right (hE.trans (I.ordinary.energies σ θ c)) _).trans ?_
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _),← mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h₂ hη)
  have ht {k : ℕ} {F : SlotField k} {B : Sharp.Frame.SlabField 0 k}
      (hB : EqOn B ((L.graphChart σ θ).planeField c F) (ClosedData.cylinder 0 S R₂))
      (hE : (L.graphChart σ θ).maxNorm c S (fieldLength G.transported σ θ F) ≤
        (L.graphChart σ θ).fiveMaxima c S) :
      Sharp.xt S 2 ⊤ (((L.branch I.comparison σ θ).chart c).length B) ≤
        ENNReal.ofReal (sharpCost Λ D K C C_o C_ℓ * η) :=
    (L.branch_strong I.comparison σ θ c hB).trans ((hE.trans (I.ordinary.graph σ θ c)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h₁ hη)))
  have hθ := mem_univ θ
  have e₁ (x z k b d n q : ℝ≥0∞) : x ≤ x + z + k + b + d + n + q ∧ z ≤ x + z + k + b + d + n + q ∧
      k ≤ x + z + k + b + d + n + q ∧ b ≤ x + z + k + b + d + n + q ∧
      d ≤ x + z + k + b + d + n + q ∧ q ≤ x + z + k + b + d + n + q := by
    have h₆ : x + z + k + b + d + n ≤ x + z + k + b + d + n + q := le_self_add
    have h₅ : x + z + k + b + d ≤ x + z + k + b + d + n + q := le_self_add.trans h₆
    have h₄ : x + z + k + b ≤ x + z + k + b + d + n + q := le_self_add.trans h₅
    have h₃ : x + z + k ≤ x + z + k + b + d + n + q := le_self_add.trans h₄
    have h₂ : x + z ≤ x + z + k + b + d + n + q := le_self_add.trans h₃
    exact ⟨le_self_add.trans h₂,le_add_self.trans h₂,le_add_self.trans h₃,le_add_self.trans h₄,
      le_add_self.trans h₅,le_add_self⟩
  have he := e₁ (faceEnergy G.transported σ θ c S (chiField G.transported σ θ))
    (faceEnergy G.transported σ θ c S (zetaField G.transported σ θ))
    (faceEnergy G.transported σ θ c S (kappaField G.transported σ θ))
    (faceEnergy G.transported σ θ c S (kappaBarField G.transported σ θ))
    (faceEnergy G.transported σ θ c S (defectField G.transported σ θ))
    (faceEnergy G.transported σ θ c S (nuField G.transported σ θ))
    (faceEnergy G.transported σ θ c S (secondField G.transported σ θ))
  exact {
    oriented := L.branch_oriented I.comparison σ θ c
    continuous := L.branch_paths I.comparison σ θ c I.paths
    chi := hs (FixedFace.screen_tensor (FixedFace.chi_field _) hθ)
      (fun _ hz => L.chi_eq I.comparison σ θ c hz) he.1
    zeta := hs (FixedFace.screen_tensor (FixedFace.zeta_field _) hθ)
      (fun _ hz => L.zeta_eq I.comparison σ θ c hz) he.2.1
    kappa := hs (FixedFace.screen_tensor (FixedFace.kappa_field _) hθ)
      (fun _ hz => L.kappa_eq I.comparison σ θ c hz) he.2.2.1
    kappaBar := hs (FixedFace.screen_tensor (FixedFace.kappaBar_field _) hθ)
      (fun _ hz => L.kappaBar_eq I.comparison σ θ c hz) he.2.2.2.1
    defect := hs (FixedFace.screen_tensor (FixedFace.defect_fields _).1 hθ)
      (fun _ hz => L.defect_eq I.comparison σ θ c hz) he.2.2.2.2.1
    kP := hs (FixedFace.screen_tensor (FixedFace.second_field _) hθ)
      (fun _ hz => L.second_eq I.comparison σ θ c hz) he.2.2.2.2.2
    strong_chi := ht (fun _ hz => L.chi_eq I.comparison σ θ c hz)
      (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add)))
    strong_zeta := ht (fun _ hz => L.zeta_eq I.comparison σ θ c hz)
      (le_add_self.trans (le_self_add.trans (le_self_add.trans le_self_add)))
    flux := (L.branch_flux I.comparison σ θ c).trans_le ((I.flux σ θ c).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul h₃ I.small.2 I.small.1 (by linarith))))
    lapse := (L.branch_lapse I.comparison σ θ c I.lapse I.small.1).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul h₄ I.small.2 I.small.1 (by linarith)))
    rays := (L.branch_rays I.comparison σ θ c).trans (I.rays σ θ c) }

/-- The graph branch of the labels with the constant `K_sh`. -/
def branch : Bootstrap.Branch (sharpCost Λ D K C C_o C_ℓ) S σ θ :=
  (L.branch I.comparison σ θ).enlarge (I.cost_bounds hK).2.1

/-- All rows of the prefix on the level c. -/
theorem bounds : (I.branch hK σ θ).Bounds c p r η := by
  have hc := I.cost_bounds hK
  have hη : 0 ≤ η := I.small.1.trans I.small.2
  exact (I.graph_bounds hK σ θ c).bounds hc.2.1 le_rfl hη
    (L.branch_rows I.comparison σ θ c I.cap hc.2.1
      (mul_le_mul hc.2.2.2.1 I.input I.cap.nonneg (zero_le_one.trans hc.1)))

/-- The positive prefix of the graph branches. The product, its lapse, its metrics and its
orientation are the same for all signs and angles. -/
def positive : Bootstrap.Positive p (sharpCost Λ D K C C_o C_ℓ) r η S where
  branch := I.branch hK
  lapse _ _ _ _ _ _ := rfl
  metric _ _ _ _ _ _ := rfl
  orientation _ _ _ _ _ _ := rfl
  bounds := I.bounds hK

/-- The prefix of `st:fd112-2:prefix` at `(K_sh,r,η)`, for every Fourier cutoff. -/
def sharpPrefix (A : Sharp.Cutoff) :
    Bootstrap.Prefix A p (sharpCost Λ D K C C_o C_ℓ) r η S where
  one := (I.cost_bounds hK).1
  ray := I.ray
  size := ⟨I.small.1.trans I.small.2,I.size⟩
  time := ⟨G.length.le,G.time⟩
  positive _ := I.positive hK
  singleton h := absurd h G.length.ne'

/-- The branch of the prefix with sign σ and angle θ is the graph branch of the labels. -/
theorem sharpPrefix_branch (A : Sharp.Cutoff) (hS : 0 < S) :
    ((I.sharpPrefix hK A).positive hS).branch σ θ = I.branch hK σ θ := rfl

/-- The parallel frame of the prefix on a face is the frame of every planar setting in the graph
labels. -/
theorem selection_frame (A : Sharp.Cutoff) (hη : 0 < η) {K' : ℝ}
    (Q : (L.graphChart σ θ).PlanarSetting c K') {t : ℝ} (ht : t ∈ Icc 0 S) (y : R₂) :
    (Bootstrap.Selection.mk (I.sharpPrefix hK A) G.length hη σ θ c).setting.e t y =
      Q.A.e t y :=
  (Q.frame_eq I.comparison
    (Bootstrap.Selection.mk (I.sharpPrefix hK A) G.length hη σ θ c).setting.parallel
    (Bootstrap.Selection.mk (I.sharpPrefix hK A) G.length hη σ θ c).initial ht y).symm

end PrefixLabels.SharpInputs

/-! ### The lemma for prefix inputs -/

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {P : Choices p} {D₁ : CutoffInput p} {hs : D₁.d.η.toReal ≤ P.threshold} {z : Sizes}

/-- The hypotheses of `st:fd152-2:sharp` for prefix inputs with labels. The flux bound is
`st:fd152-2:flux`. -/
theorem Inputs.sharpInputs (I : Inputs P D₁ hs S d z) {hc : Compared I.toFramed Λ}
    {L : I.Labels hc} {q : Profiles} {C C_o C_ℓ r : ℝ} (H : L.Comparison D)
    (hC : CapBounds L.toLabelCharts q D₁.d.η.toReal C) (ho : I.Ordinary L C_o)
    (hℓ : I.LapseBounded C_ℓ) (hr : r ∈ Icc 0 1)
    (hQ : ∀ (σ : Sign) (θ : Sphere) (a : ℝ), rayRow I.transported σ θ a S ≤ ENNReal.ofReal r)
    (hp : L.Paths) : L.SharpInputs q D C C_o C_ℓ D₁.d.η.toReal z.m z.η r where
  small := ⟨z.m_mem.1.le,z.m_le⟩
  size := z.unit
  input := I.input
  ray := hr
  comparison := H
  cap := hC
  ordinary := ho
  lapse := hℓ
  flux := I.flux I.orientation
  rays := hQ
  paths := hp

/-- **Lemma** `st:fd152-2:sharp`. Prefix inputs with normal comparison Λ and labels with comparison
D, with cap, ordinary and lapse bounds, the first broad row at the size `r ≤ 1` and the paths of the
labels give the prefix of `st:fd112-2:prefix` at `(K_sh,r,η)`. The Fourier cutoff is arbitrary and
the heat profiles are those of the cap bounds. -/
def Inputs.sharpPrefix (I : Inputs P D₁ hs S d z) {hc : Compared I.toFramed Λ}
    {L : I.Labels hc} {q : Profiles} {C C_o C_ℓ r K : ℝ} (hK : 1 ≤ K) (H : L.Comparison D)
    (hC : CapBounds L.toLabelCharts q D₁.d.η.toReal C) (ho : I.Ordinary L C_o)
    (hℓ : I.LapseBounded C_ℓ) (hr : r ∈ Icc 0 1)
    (hQ : ∀ (σ : Sign) (θ : Sphere) (a : ℝ), rayRow I.transported σ θ a S ≤ ENNReal.ofReal r)
    (hp : L.Paths) (F : Sharp.Cutoff) :
    Bootstrap.Prefix F q (sharpCost Λ D K C C_o C_ℓ) r z.η S :=
  (I.sharpInputs H hC ho hℓ hr hQ hp).sharpPrefix hK F

end Curvature.Strategy.Provisional
