import Curvature.Strategy.Norms
import Curvature.Measure.Coarea.Boundary

/-!
# Weak frame derivatives and cap traces

Item (N4) of `st:strategyoftheproof:setting`. The derivative along a frame vector of a
locally integrable function on an open prefix is the distribution with test pairing
`-∫ B div (v e_μ) dM`. Words of derivatives act on distributions, the first letter being the
outermost derivative. The value at a cap is the essential one-sided limit in time of the
pairings with compact smooth tests in the labels and the fixed initial measure.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Strategy.Slab

local notation "S₃" => 𝓘(ℝ,Harmonic.X)
local notation "A₄" => 𝓡∂ 4

universe u
variable (S : Slab.{u})

/-- The open part of the slab at times in `(0,s)`. -/
def inner (s : ℝ) : Set S.M := S.t ⁻¹' Ioo 0 s

theorem inner_open (s : ℝ) : IsOpen (S.inner s) :=
  isOpen_Ioo.preimage S.maximal.clock_smooth.continuous

theorem inner_mono {r s : ℝ} (h : r ≤ s) : S.inner r ⊆ S.inner s :=
  preimage_mono (Ioo_subset_Ioo_right h)

/-- Interior compact smooth tests. -/
structure Test (s : ℝ) (v : S.M → ℝ) : Prop where
  smooth : SmoothScalar A₄ v
  compact : HasCompactSupport v
  support : tsupport v ⊆ S.inner s

/-- The formal adjoint `v ↦ -div (v e_μ)` of a frame derivative. -/
def adj (μ : Fin 4) (v : S.M → ℝ) : S.M → ℝ :=
  fun p => -Coarea.divergence S.metric.toSmoothMetric (fun q => v q • S.e μ q) p

/-- The formal adjoint of a word of frame derivatives. -/
def adjWord : List (Fin 4) → (S.M → ℝ) → S.M → ℝ
  | [], v => v
  | μ :: w, v => adjWord w (S.adj μ v)

/-- `F` represents the weak derivative of `B` along the word `w` on the open prefix. -/
structure Represents (s : ℝ) (w : List (Fin 4)) (B F : S.M → ℝ) : Prop where
  source : LocallyIntegrableOn B (S.inner s) S.dM
  target : LocallyIntegrableOn F (S.inner s) S.dM
  equation : ∀ v, S.Test s v → ∫ p, F p * v p ∂S.dM = ∫ p, B p * S.adjWord w v p ∂S.dM

/-- One-sided trace at the time `c`, taken along the times in `I`. -/
structure Trace (I : Set ℝ) (c : ℝ) (F : S.M → ℝ) (F₀ : S.Leaf S.zero → ℝ) : Prop where
  integrable : LocallyIntegrable F₀ (S.μ S.zero)
  limit : ∀ v : S.Leaf S.zero → ℝ, ContMDiff S₃ 𝓘(ℝ,ℝ) ∞ v → HasCompactSupport v →
    Tendsto (fun u => ∫ z, F (S.X (u,z)) * v z ∂S.μ S.zero) (𝓝[I] c ⊓ ae volume)
      (𝓝 (∫ z, F₀ z * v z ∂S.μ S.zero))

variable {S}

theorem Test.mono {r s : ℝ} (h : r ≤ s) {v : S.M → ℝ} (hv : S.Test r v) : S.Test s v :=
  ⟨hv.smooth,hv.compact,hv.support.trans (S.inner_mono h)⟩

theorem Represents.mono {r s : ℝ} (h : r ≤ s) {w : List (Fin 4)} {B F : S.M → ℝ}
    (hF : S.Represents s w B F) : S.Represents r w B F :=
  ⟨hF.source.mono_set (S.inner_mono h),hF.target.mono_set (S.inner_mono h),
    fun v hv => hF.equation v (hv.mono h)⟩

theorem Trace.mono {I I' : Set ℝ} (h : I ⊆ I') {c : ℝ} {F : S.M → ℝ} {F₀ : S.Leaf S.zero → ℝ}
    (hF : S.Trace I' c F F₀) : S.Trace I c F F₀ :=
  ⟨hF.integrable,fun v hv hc => (hF.limit v hv hc).mono_left
    (inf_le_inf_right _ (nhdsWithin_mono _ h))⟩

variable (S)

/-- A representative that is continuous up to the time `c` has its restriction as trace. -/
theorem trace_of_continuous {F : S.M → ℝ} {s c : ℝ} (hs : s ≤ S.τ) (hc : c ∈ Icc 0 s)
    (hF : ContinuousOn F (S.cut s)) {I : Set ℝ} (hI : I ⊆ Icc 0 s) :
    S.Trace I c F fun z => F (S.X (c,z)) := by
  have hJ {u : ℝ} (hu : u ∈ Icc 0 s) : u ∈ S.J.carrier := ⟨hu.1,hu.2.trans hs⟩
  let G : Icc 0 s → S.Leaf S.zero → ℝ := fun u z => F (S.X (u,z))
  have hX : Continuous fun y : Icc 0 s × S.Leaf S.zero => S.X (y.1,y.2) :=
    S.home.continuous.comp
      (((continuous_subtype_val.comp continuous_fst).subtype_mk fun y => hJ y.1.property).prodMk
        continuous_snd)
  have hG : Continuous (Function.uncurry G) :=
    hF.comp_continuous hX fun y => by
      rw [cut,mem_preimage,S.t_X ⟨y.1,hJ y.1.property⟩]
      exact y.1.property
  have hG₀ : Continuous fun z => F (S.X (c,z)) := hG.comp (Continuous.prodMk_right (⟨c,hc⟩ : Icc 0 s))
  refine ⟨hG₀.locallyIntegrable,fun v hv hv' => ?_⟩
  have hK : IsCompact (tsupport v) := hv'
  have hP : Continuous fun u : Icc 0 s => ∫ z in tsupport v, G u z * v z ∂S.μ S.zero :=
    continuous_parametric_integral_of_continuous
      (hG.mul (hv.continuous.comp continuous_snd)) hK
  have he (u : ℝ) : ∫ z in tsupport v, F (S.X (u,z)) * v z ∂S.μ S.zero =
      ∫ z, F (S.X (u,z)) * v z ∂S.μ S.zero :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      rw [image_eq_zero_of_notMem_tsupport hz,mul_zero]
  have hQ : ContinuousOn (fun u => ∫ z, F (S.X (u,z)) * v z ∂S.μ S.zero) (Icc 0 s) := by
    rw [continuousOn_iff_continuous_restrict]
    refine hP.congr fun u => he u
  exact ((hQ c hc).mono hI).mono_left inf_le_left

end Curvature.Strategy.Slab
