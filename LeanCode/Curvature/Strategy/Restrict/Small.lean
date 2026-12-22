import Curvature.Strategy.Small
import Curvature.Strategy.Restrict.Weak
import Curvature.Strategy.Restrict.Inverse
import Curvature.Reduction.SmallData.Isometry

/-!
# Restrictions and extensions of small Coulomb slabs

Definition `st:strategyoftheproof:setting`. All of (S1) to (S5) hold for the restriction of
a small Coulomb slab to `[0,s]` with the same parameters. An extension is a small Coulomb
slab over a longer interval whose restriction is isometric to the given slab, with the same
clock and frame.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Strategy

open DivCurl (arrayNorm)

local notation "S₃" => 𝓘(ℝ,Harmonic.X)
local notation "A₄" => 𝓡∂ 4

universe u

namespace Slab

variable {S : Slab.{u}}

theorem InitialValue.mono {r s : ℝ} (h : r ≤ s) {w : List (Fin 4)} {B : S.M → ℝ}
    {b : S.Leaf S.zero → ℝ} (hb : S.InitialValue s w B b) : S.InitialValue r w B b := by
  obtain ⟨F,hF,ht⟩ := hb
  exact ⟨F,hF.mono h,ht.mono (Ioo_subset_Ioo_right h)⟩

theorem InitialFrame.mono {r s : ℝ} (h : r ≤ s) {B : Fin 3 × Pair → S.M → ℝ}
    {b₁ : Fin 3 × Fin 3 × Pair → S.Leaf S.zero → ℝ}
    {b₂ : Fin 3 × Fin 4 × Fin 3 × Pair → S.Leaf S.zero → ℝ} {δ : ℝ}
    (hb : S.InitialFrame s B b₁ b₂ δ) : S.InitialFrame r B b₁ b₂ δ :=
  ⟨hb.potential.mono (Icc_subset_Icc_right h),fun a => (hb.first a).mono h,
    fun a => (hb.second a).mono h,hb.first_two,hb.second_two,hb.bound⟩

variable {s : ℝ} (h₀ : 0 < s) (hs : s ≤ S.τ)

theorem InitialValue.restrict {r : ℝ} (hr : r ≤ s) {w : List (Fin 4)} {B : S.M → ℝ}
    {b : S.Leaf S.zero → ℝ} (hb : S.InitialValue r w B b) :
    (S.restrict h₀ hs).InitialValue r w (B ∘ S.inc h₀ hs) (b ∘ S.label h₀ hs) := by
  obtain ⟨F,hF,ht⟩ := hb
  exact ⟨_,hF.restrict h₀ hs hr,ht.restrict h₀ hs hr⟩

/-- Norms on a retained leaf, in the initial labels. -/
theorem restrict_slice (q : ℝ≥0∞) (f : S.M → ℝ) {r : ℝ} (hr : r ∈ Icc 0 s) :
    (S.restrict h₀ hs).slice q (f ∘ S.inc h₀ hs) r = S.slice q f r := by
  have h := (S.label_volume h₀ hs).map_eq
  rw [slice,slice,← h,((S.label h₀ hs).toHomeomorph.measurableEmbedding.eLpNorm_map_measure
    (f := S.label h₀ hs) (g := fun z => f (S.X (r,z))))]
  exact congrArg (fun F => eLpNorm F q _) (funext fun z => congrArg f (S.inc_X h₀ hs hr z))

theorem restrict_len {ι : Type*} [Fintype ι] (U : ι → S.M → ℝ) :
    (S.restrict h₀ hs).len (fun a => U a ∘ S.inc h₀ hs) = S.len U ∘ S.inc h₀ hs := rfl

/-- The initial frame bounds restrict. -/
theorem InitialFrame.restrict {r : ℝ} (hr : r ≤ s) {B : Fin 3 × Pair → S.M → ℝ}
    {b₁ : Fin 3 × Fin 3 × Pair → S.Leaf S.zero → ℝ}
    {b₂ : Fin 3 × Fin 4 × Fin 3 × Pair → S.Leaf S.zero → ℝ} {δ : ℝ}
    (hb : S.InitialFrame r B b₁ b₂ δ) :
    (S.restrict h₀ hs).InitialFrame r (fun a => B a ∘ S.inc h₀ hs)
      (fun a => b₁ a ∘ S.label h₀ hs) (fun a => b₂ a ∘ S.label h₀ hs) δ := by
  have hm := S.label_volume h₀ hs
  have hz : (0:ℝ) ∈ Icc 0 s := ⟨le_rfl,h₀.le⟩
  refine ⟨hb.potential.restrict h₀ hs,fun a => (hb.first a).restrict h₀ hs hr,
    fun a => (hb.second a).restrict h₀ hs hr,fun a => (hb.first_two a).comp_measurePreserving hm,
    fun a => (hb.second_two a).comp_measurePreserving hm,?_⟩
  have hA : (S.restrict h₀ hs).A = fun a => S.A a ∘ S.inc h₀ hs := funext (S.restrict_A h₀ hs)
  have hf : (S.restrict h₀ hs).full (S.restrict h₀ hs).A =
      fun a => S.full S.A a ∘ S.inc h₀ hs := by
    funext a p
    rw [hA]
    exact restrict_d h₀ hs (S.conn_smooth _ _ _).mdifferentiable _ p
  have hg : (S.restrict h₀ hs).grad (S.restrict h₀ hs).A₀ =
      fun a => S.grad S.A₀ a ∘ S.inc h₀ hs := by
    funext a p
    rw [show (S.restrict h₀ hs).A₀ = fun a => S.A₀ a ∘ S.inc h₀ hs from
      funext (S.restrict_A₀ h₀ hs)]
    exact restrict_d h₀ hs (S.conn_smooth _ _ _).mdifferentiable _ p
  have he : MeasurableEmbedding (S.label h₀ hs) :=
    (S.label h₀ hs).toHomeomorph.measurableEmbedding
  have hn {ι : Type} [Fintype ι] (b : ι → S.Leaf S.zero → ℝ) :
      eLpNorm (fun z => arrayNorm fun a => (b a ∘ S.label h₀ hs) z) 2
        ((S.restrict h₀ hs).μ (S.restrict h₀ hs).zero) =
      eLpNorm (fun z => arrayNorm fun a => b a z) 2 (S.μ S.zero) := by
    rw [← hm.map_eq,he.eLpNorm_map_measure]
    rfl
  rw [hf,hg,hA,restrict_len,restrict_len,restrict_len,restrict_slice h₀ hs _ _ hz,
    restrict_slice h₀ hs _ _ hz,restrict_slice h₀ hs _ _ hz,hn,hn]
  exact hb.bound

/-- The Coulomb condition restricts. -/
theorem coulomb_restrict (h : S.setting.Coulomb) : (S.restrict h₀ hs).setting.Coulomb := by
  rw [coulomb_iff] at h ⊢
  intro p j l
  have hc (μ α β : Fin 4) : (S.restrict h₀ hs).conn μ α β = S.conn μ α β ∘ S.inc h₀ hs :=
    funext (S.restrict_conn h₀ hs μ α β)
  simp only [hc,Function.comp_apply]
  refine Eq.trans ?_ (h (S.inc h₀ hs p) j l)
  exact congrArg₂ (· - ·) (Finset.sum_congr rfl fun i _ =>
    restrict_d h₀ hs (S.conn_smooth _ _ _).mdifferentiable _ p) rfl

end Slab

open Slab

/-- The restriction of a small Coulomb slab is a small Coulomb slab with the same
parameters. -/
theorem Small.restrict {S : Slab.{u}} {C ε : ℝ} (h : Small S C ε) {s : ℝ} (h₀ : 0 < s)
    (hs : s ≤ S.τ) : Small (S.restrict h₀ hs) C ε := by
  obtain ⟨r,hr,B,b₁,b₂,hb⟩ := h.initial
  have hc : ConnectedSpace ((S.restrict h₀ hs).Leaf (S.restrict h₀ hs).zero) :=
    letI := h.connected
    (S.label h₀ hs).symm.surjective.connectedSpace (S.label h₀ hs).symm.continuous
  refine ⟨h.constant,h.size,hs.trans h.time,hc,?_,coulomb_restrict h₀ hs h.coulomb,?_⟩
  · exact Reduction.SmallData.of_isometry (D := (S.restrict h₀ hs).datum _ hc)
      (D' := S.datum S.zero h.connected) (S.label h₀ hs)
      (S.leaf_metric h₀ hs (S.restrict h₀ hs).zero)
      (S.leaf_second h₀ hs (S.restrict h₀ hs).zero) h.data
  · exact ⟨min r s,⟨lt_min hr.1 h₀,min_le_right r s⟩,_,_,_,
      (hb.mono (min_le_left r s)).restrict h₀ hs (min_le_right r s)⟩

/-- An extension of the slab `S` over the longer interval `[0,T']`: a small Coulomb slab over
`[0,T']` with an isometry of `S` onto its restriction to the times of `S` that preserves the
clock and the frame. -/
structure Extension (S : Slab.{u}) (C ε T' : ℝ) where
  slab : Slab.{u}
  final : slab.τ = T'
  longer : S.τ < slab.τ
  small : Small slab C ε
  map : S.M ≃ₘ^∞⟮A₄,A₄⟯ (slab.restrict S.positive longer.le).M
  metric : inducedField A₄ A₄ map (slab.restrict S.positive longer.le).g = S.g
  clock : ∀ p, (slab.restrict S.positive longer.le).t (map p) = S.t p
  frame : ∀ μ p, mfderiv A₄ A₄ map p (S.e μ p) = (slab.restrict S.positive longer.le).e μ (map p)

end Curvature.Strategy
