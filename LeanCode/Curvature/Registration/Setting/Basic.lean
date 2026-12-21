import Curvature.Registration.Reference
import Curvature.Registration.Scalar

/-!
# Input to the registration construction

Definition 32.5 (E1)–(E4). The carriers are the physical spacetime,
its label space, the terminal leaf, and the reference spacetime.
The embedding is used only on the indicated open set. Both compact
cutoffs are written as their global extensions by zero.

See `st:registration:reference-setting`.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration

open Harmonic (X)
open Temporal (Leaf inclusion Model)
open Scalar (Target)

local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Target)
variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {F : ℝ × N → M}
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold S ∞ N]
    [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N]
    [ConnectedSpace N] {T : ℝ} {γ : BilinearField S N}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    {P : Type*} [TopologicalSpace P] [T2Space P] [SecondCountableTopology P]
    [ChartedSpace Target P] [IsManifold D₄ ∞ P]

structure Setting (h : Physical I g J t F 0 T γ) (c : J) (R : Reference P) where
  top : c.val = T
  smooth : h.Smooth
  vacuum : h.Vacuum
  Q₁ : Set Target
  Q₂ : Set Target
  U₁ : Set Target
  compact₁ : IsCompact Q₁
  compact₂ : IsCompact Q₂
  open₁ : IsOpen U₁
  inner : Q₁ ⊆ U₁
  outer : closure U₁ ⊆ Q₂
  chart : Q₂ ⊆ R.V
  χ : Target → ℝ
  χ_smooth : ContDiff ℝ ∞ χ
  χ_one : EqOn χ 1 U₁
  χ_support : tsupport χ ⊆ Q₂
  out : Target
  outside : out ∉ Q₂
  U : Set (Leaf J t c)
  openSet : IsOpen U
  ψ : Leaf J t c → P
  embedding : Topology.IsEmbedding (U.restrict ψ)
  ψ_smooth : ContMDiffOn S D₄ ∞ ψ U
  image : MapsTo ψ U R.y.source
  zero : ∀ q ∈ U, R.τ (ψ q) = 0
  first : ∀ q ∈ U, inducedField S D₄ ψ R.g q = inducedField S I (inclusion J t c) g q
  second : ∀ q ∈ U, inducedField S D₄ ψ R.k q = h.second c q
  base : Set (Leaf J t c)
  compact : IsCompact base
  subset : base ⊆ U
  κ : Leaf J t c → ℝ
  κ_smooth : ContMDiff S 𝓘(ℝ,ℝ) ∞ κ
  κ_compact : HasCompactSupport κ
  κ_support : tsupport κ ⊆ U
  κ_one : ∀ᶠ q in 𝓝ˢ base, κ q = 1

variable {h : Physical I g J t F 0 T γ} {c : J} {R : Reference P}
    {Y : M → Target} {L : ∀ p : M, TangentSpace I p →L[ℝ] Target}

namespace Setting

variable (d : Setting h c R)

theorem sub₂ : d.U₁ ⊆ d.Q₂ := subset_closure.trans d.outer

theorem subV : d.U₁ ⊆ R.V := d.sub₂.trans d.chart

theorem axis : FutureAxis R.G R.ν d.U₁ := R.futureAxis d.subV

theorem ψ_immersion {q : Leaf J t c} (hq : q ∈ d.U) :
    Function.Injective (mfderiv S D₄ d.ψ q) := by
  intro u v he
  by_contra hn
  have hp := (h.slice_riemannian c).positive q _ (sub_ne_zero.mpr hn)
  rw [← d.first q hq,inducedField_apply,map_sub,he,sub_self,map_zero] at hp
  exact lt_irrefl _ hp

def target := R.y ∘ d.ψ

theorem target_smooth : ContMDiffOn S D₄ ∞ d.target d.U :=
  R.smooth.comp d.ψ_smooth d.image

theorem target_mem : MapsTo d.target d.U R.V := fun _ hq => R.y.map_source (d.image hq)

def Y₀ := Terminal.Y₀ d.κ d.target d.out

def Y₁ := Terminal.Y₁ d.κ d.target R.ν

def B := Terminal.B d.χ R.G

theorem Y₀_smooth : ContMDiff S D₄ ∞ d.Y₀ :=
  Terminal.Y₀_smooth d.openSet d.κ_smooth d.κ_support d.target_smooth

theorem Y₁_smooth : ContMDiff S D₄ ∞ d.Y₁ :=
  Terminal.Y₁_smooth d.openSet d.κ_smooth d.κ_support d.target_smooth d.target_mem R.ν_smooth

theorem traces {q : Leaf J t c} (hq : q ∈ d.base) :
    d.Y₀ q = d.target q ∧ d.Y₁ q = R.ν (d.target q) := by
  have he : d.κ q = 1 := show q ∈ {x | d.κ x = 1} from
    mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp d.κ_one q hq)
  exact Terminal.traces_eq he

theorem Y₁_bound : ∃ C : ℝ, ∀ x, ‖d.Y₁ x‖ ≤ C :=
  Terminal.Y₁_bound d.openSet d.κ_smooth d.κ_compact d.κ_support
    d.target_smooth d.target_mem R.ν_smooth

theorem B_smooth : ContDiff ℝ ∞ d.B :=
  Terminal.B_smooth R.isMetricOn d.χ_smooth (d.χ_support.trans d.chart)

theorem B_bound : ∃ C : ℝ, ∀ x, ‖d.B x‖ ≤ C :=
  Terminal.B_bound R.isMetricOn d.χ_smooth (d.compact₂.of_isClosed_subset (isClosed_tsupport _)
    d.χ_support) (d.χ_support.trans d.chart)

theorem B_eq : EqOn d.B (Chart.christoffel R.G) d.U₁ := Terminal.B_eq d.χ_one

abbrev Choice := Terminal.Choice R.G R.ν d.Q₂ d.Y₁

theorem choice : Nonempty d.Choice := R.choice d.compact₂ d.chart d.Y₁_bound

theorem fix (a : d.Choice) :
    ∀ y ∈ d.U₁, ∀ w, R.G y w w = -1 → R.G y w (R.ν y) ≤ 0 →
      -R.G y w (R.ν y) ≤ 5 → a.A w = w :=
  fun _ hy _ => a.A_unit (d.sub₂ hy)

theorem construct (a : d.Choice) :
    ∃ (Y : M → Target) (L : ∀ p : M, TangentSpace I p →L[ℝ] Target),
      Scalar.Solution h c d.Y₀ d.Y₁ a.A d.B Y L ∧
      ∀ Y' L', Scalar.Solves h c d.Y₀ d.Y₁ a.A d.B Y' L' → Y' = Y ∧ L' = L :=
  Scalar.scalar_existence h d.smooth a.A_smooth d.B_smooth a.A_bound d.B_bound
    d.top d.Y₀_smooth d.Y₁_smooth a.A_Y₁

end Setting
end Curvature.Registration
