import Curvature.LowReference.Forcing.Represent
import Curvature.LowReference.Prefix.Prefix
import Curvature.Strategy.Restrict.Small

/-!
# The initial bound of the smooth potential

For `st:fd180-2:remainder`. The initial inequality (S5) bounds the one-sided traces of weak
derivatives of some potential on some initial interval. The potential and the representatives are
unique almost everywhere, and a trace in the sense of distributions determines its limit. So on
the initial leaf these traces are the classical derivatives of the smooth potential of the record.
In the labels this gives the bound of `dA`, `dB` and `d𝛛B` in `L²` of the initial leaf.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Strategy.Slab

open DivCurl (arrayNorm)

local notation "S₃" => 𝓘(ℝ,Harmonic.X)
local notation "A₄" => 𝓡∂ 4

universe u
variable {S : Slab.{u}}

/-- The filter of the essential one-sided limits at the initial time is proper. -/
theorem trace_neBot {r : ℝ} (hr : 0 < r) : (𝓝[Ioo 0 r] (0:ℝ) ⊓ ae volume).NeBot := by
  rw [inf_neBot_iff]
  intro U hU V hV
  rw [nhdsWithin_Ioo_eq_nhdsGT hr] at hU
  obtain ⟨u,hu,hU⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hU
  by_contra hn
  have h : Ioo 0 u ⊆ Vᶜ := fun x hx hV => hn ⟨x,hU hx,hV⟩
  have h₀ : volume (Ioo 0 u) = 0 := measure_mono_null h (mem_ae_iff.mp hV)
  rw [Real.volume_Ioo,sub_zero,ENNReal.ofReal_eq_zero] at h₀
  exact absurd hu (not_lt.mpr h₀)

/-- The trace at the initial leaf only depends on the class of the function on the slab. -/
theorem Trace.ae_eq {F F' : S.M → ℝ} {b b' : S.Leaf S.zero → ℝ}
    (hF : S.Trace (Ioo 0 S.τ) 0 F b) (hF' : S.Trace (Ioo 0 S.τ) 0 F' b') (h : F =ᵐ[S.dM] F') :
    b =ᵐ[S.μ S.zero] b' := by
  haveI := trace_neBot S.positive
  haveI : LocallyCompactSpace (S.Leaf S.zero) := Manifold.locallyCompact_of_finiteDimensional S₃
  refine ae_eq_of_integral_contMDiff_smul_eq S₃ hF.integrable hF'.integrable fun v hv hc => ?_
  have he : (fun u => ∫ z, F (S.X (u,z)) * v z ∂S.μ S.zero) =ᶠ[𝓝[Ioo 0 S.τ] 0 ⊓ ae volume]
      fun u => ∫ z, F' (S.X (u,z)) * v z ∂S.μ S.zero := by
    have h₁ : ∀ᶠ u in 𝓝[Ioo 0 S.τ] (0:ℝ) ⊓ ae volume, u ∈ Ioo 0 S.τ :=
      mem_inf_of_left self_mem_nhdsWithin
    have h₂ : ∀ᶠ u in 𝓝[Ioo 0 S.τ] (0:ℝ) ⊓ ae volume,
        u ∈ S.J.carrier → ∀ᵐ z ∂S.μ S.zero, F (S.X (u,z)) = F' (S.X (u,z)) :=
      mem_inf_of_right ((ae_restrict_iff' measurableSet_Icc).mp (S.leaves_of_ae h))
    filter_upwards [h₁,h₂] with u hu h
    exact integral_congr_ae ((h ⟨hu.1.le,hu.2.le⟩).mono fun z hz => congrArg (· * v z) hz)
  have hl := tendsto_nhds_unique (hF.limit v hv hc) ((hF'.limit v hv hc).congr' he.symm)
  simpa only [smul_eq_mul,mul_comm] using hl

/-- The initial value of a weak derivative is the one of its continuous representative. -/
theorem InitialValue.classical {w : List (Fin 4)} {B f F : S.M → ℝ} {b : S.Leaf S.zero → ℝ}
    (hb : S.InitialValue S.τ w B b) (hB : B =ᵐ[S.dM] f) (hf : S.Represents S.τ w f F)
    (hF : Continuous F) : b =ᵐ[S.μ S.zero] fun z => F (S.X (0,z)) := by
  obtain ⟨G,hG,ht⟩ := hb
  exact ht.ae_eq (S.trace_of_continuous le_rfl ⟨le_rfl,S.positive.le⟩ hF.continuousOn
    Ioo_subset_Icc_self) (hG.ae_eq hf hB)

/-- The initial inequality with the classical derivatives of the smooth potential, if the traces
are taken on the whole slab. -/
theorem InitialFrame.classical_last {B B' : Fin 3 × Pair → S.M → ℝ}
    {b₁ : Fin 3 × Fin 3 × Pair → S.Leaf S.zero → ℝ}
    {b₂ : Fin 3 × Fin 4 × Fin 3 × Pair → S.Leaf S.zero → ℝ} {δ : ℝ}
    (h : S.InitialFrame S.τ B b₁ b₂ δ) (hB : S.SmoothPotential B') :
    S.slice 2 (S.len S.A) 0 + S.slice 2 (S.len (S.full S.A)) 0 +
      S.slice 2 (S.len (S.grad S.A₀)) 0 + S.slice 2 (S.len (S.grad B')) 0 +
      S.slice 2 (S.len (S.grad (S.full B'))) 0 ≤ ENNReal.ofReal δ := by
  have he (a : Fin 3 × Pair) : B a =ᵐ[S.dM] B' a := by
    obtain ⟨F,hF,-⟩ := h.first (0,a)
    exact h.potential.ae_eq hB.potential hF.source (smooth_locallyIntegrable (hB.smooth a) _)
  have h₁ : ∀ᵐ z ∂S.μ S.zero, ∀ a, b₁ a z = S.grad B' a (S.X (0,z)) :=
    ae_all_iff.mpr fun a => (h.first a).classical (he a.2) (represents_d (hB.smooth a.2) _)
      (grad_smooth hB.smooth a).mdifferentiable.continuous
  have h₂ : ∀ᵐ z ∂S.μ S.zero, ∀ a, b₂ a z = S.grad (S.full B') a (S.X (0,z)) :=
    ae_all_iff.mpr fun a => (h.second a).classical (he a.2.2)
      (represents_dd (hB.smooth a.2.2) _ _)
      (grad_smooth (full_smooth hB.smooth) a).mdifferentiable.continuous
  refine le_of_eq_of_le ?_ h.bound
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_
  · exact eLpNorm_congr_ae (h₁.mono fun z hz => congrArg arrayNorm (funext fun a => (hz a).symm))
  · exact eLpNorm_congr_ae (h₂.mono fun z hz => congrArg arrayNorm (funext fun a => (hz a).symm))

/-- The initial inequality with the classical derivatives of the smooth potential. The interval on
which the traces are taken does not matter. -/
theorem InitialFrame.classical {s : ℝ} (hs : s ∈ Ioc 0 S.τ) {B B' : Fin 3 × Pair → S.M → ℝ}
    {b₁ : Fin 3 × Fin 3 × Pair → S.Leaf S.zero → ℝ}
    {b₂ : Fin 3 × Fin 4 × Fin 3 × Pair → S.Leaf S.zero → ℝ} {δ : ℝ}
    (h : S.InitialFrame s B b₁ b₂ δ) (hB : S.SmoothPotential B') :
    S.slice 2 (S.len S.A) 0 + S.slice 2 (S.len (S.full S.A)) 0 +
      S.slice 2 (S.len (S.grad S.A₀)) 0 + S.slice 2 (S.len (S.grad B')) 0 +
      S.slice 2 (S.len (S.grad (S.full B'))) 0 ≤ ENNReal.ofReal δ := by
  have hr := (h.restrict hs.1 hs.2 le_rfl).classical_last
    (NormalRecord.restrict_potential hB hs.1 hs.2)
  have hz : (0:ℝ) ∈ Icc 0 s := ⟨le_rfl,hs.1.le⟩
  have hl {ι : Type} [Fintype ι] {U : ι → S.M → ℝ} {V : ι → (S.restrict hs.1 hs.2).M → ℝ}
      (hV : ∀ a, V a = U a ∘ S.inc hs.1 hs.2) :
      (S.restrict hs.1 hs.2).slice 2 ((S.restrict hs.1 hs.2).len V) 0 =
        S.slice 2 (S.len U) 0 := by
    obtain rfl : V = fun a => U a ∘ S.inc hs.1 hs.2 := funext hV
    rw [restrict_len]
    exact restrict_slice hs.1 hs.2 2 _ hz
  rwa [hl (S.restrict_A hs.1 hs.2),
    hl (S.prefix_full hs.1 hs.2 (S.restrict_A hs.1 hs.2) S.A_smooth),
    hl (S.prefix_grad hs.1 hs.2 (S.restrict_A₀ hs.1 hs.2) S.A₀_smooth),
    hl (S.prefix_grad hs.1 hs.2 (fun _ => rfl) hB.smooth),
    hl (S.prefix_grad hs.1 hs.2 (S.prefix_full hs.1 hs.2 (fun _ => rfl) hB.smooth)
      (full_smooth hB.smooth))] at hr

/-! ### The labels -/

section Labels

open Bel (ChartPoint)

variable (S) (Ψ : Harmonic.X ≃ₘ^∞⟮S₃,S₃⟯ S.Leaf S.zero) {ι : Type*} [Fintype ι]

/-- The leaf norm of an array of the product is the one of the slab. -/
theorem framed_leafSize {U : ι → S.M → ℝ} {V : ι → ChartPoint → ℝ}
    (h : ∀ a, ∀ z ∈ Optical.Lapse.slab S.τ, V a z = U a (S.coords Ψ z)) (q : ℝ≥0∞) (u : S.J) :
    (S.framed Ψ).leafSize u q V = S.slice q (S.len U) u := by
  refine Eq.trans ?_ (S.framed_slice Ψ q (S.len U) u)
  refine congrArg (fun f => eLpNorm f q ((S.framed Ψ).leaf u)) (funext fun x => ?_)
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun a _ => by rw [h a (u,x) ⟨u.2,mem_univ _⟩])

variable {S}

theorem slice_mono {F G : S.M → ℝ} (h₀ : ∀ p, 0 ≤ F p) (h : ∀ p, F p ≤ G p) (q : ℝ≥0∞) (u : ℝ) :
    S.slice q F u ≤ S.slice q G u :=
  eLpNorm_mono_real fun z => by
    rw [Real.norm_of_nonneg (h₀ _)]
    exact h _

omit [Fintype ι] in
/-- The array `dTB` is a part of the array `d𝛛B`. -/
theorem grad_time_le [Fintype ι] (U : ι → S.M → ℝ) (p : S.M) :
    S.len (S.grad (S.time U)) p ≤ S.len (S.grad (S.full U)) p := by
  let e : Fin 3 × ι ↪ Fin 3 × Fin 4 × ι :=
    ⟨fun a => (a.1,0,a.2),fun a b h => Prod.ext (congrArg (fun c => c.1) h)
      (congrArg (fun c => c.2.2) h)⟩
  refine Real.sqrt_le_sqrt ?_
  refine le_of_eq_of_le ?_ (Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.map e)
    (f := fun a => S.grad (S.full U) a p ^ 2) fun _ => sq_nonneg _)
  rw [Finset.sum_map]
  rfl

/-- The initial inequality for the arrays `dA`, `dB` and `dTB` in the labels. -/
theorem InitialFrame.labels {s : ℝ} (hs : s ∈ Ioc 0 S.τ) {B B' : Fin 3 × Pair → S.M → ℝ}
    {b₁ : Fin 3 × Fin 3 × Pair → S.Leaf S.zero → ℝ}
    {b₂ : Fin 3 × Fin 4 × Fin 3 × Pair → S.Leaf S.zero → ℝ} {δ : ℝ}
    (h : S.InitialFrame s B b₁ b₂ δ) (hB : S.SmoothPotential B')
    {U : Fin 3 × Pair → ChartPoint → ℝ}
    (hU : ∀ a, ∀ z ∈ Optical.Lapse.slab S.τ, U a z = B' a (S.coords Ψ z)) :
    (S.framed Ψ).leafSize 0 2 ((S.framed Ψ).d (S.framed Ψ).pairs) +
      (S.framed Ψ).leafSize 0 2 ((S.framed Ψ).d U) +
      (S.framed Ψ).leafSize 0 2 ((S.framed Ψ).d ((S.framed Ψ).dt U)) ≤ ENNReal.ofReal δ := by
  have hT (a : Fin 3 × Pair) : ∀ z ∈ Optical.Lapse.slab S.τ,
      (S.framed Ψ).dt U a z = S.time B' a (S.coords Ψ z) := fun z hz => by
    refine Eq.trans ?_ (S.framed_D Ψ (hB.smooth a) (hU a) hz 0)
    exact (congrArg (fderivWithin ℝ (U a) (Optical.Lapse.slab S.τ) z)
      ((S.framed Ψ).e_zero hz)).symm
  have h₁ := S.framed_leafSize Ψ (U := S.grad S.A)
    (V := (S.framed Ψ).d (S.framed Ψ).pairs) (fun a z hz => S.framed_D Ψ (S.A_smooth a.2)
      (fun y hy => S.framed_conn Ψ hy _ _ _) hz a.1.succ) 2 S.zero
  have h₂ := S.framed_leafSize Ψ (U := S.grad B') (V := (S.framed Ψ).d U)
    (fun a z hz => S.framed_D Ψ (hB.smooth a.2) (hU a.2) hz a.1.succ) 2 S.zero
  have h₃ := S.framed_leafSize Ψ (U := S.grad (S.time B')) (V := (S.framed Ψ).d ((S.framed Ψ).dt U))
    (fun a z hz => S.framed_D Ψ (time_smooth hB.smooth a.2) (hT a.2) hz a.1.succ) 2 S.zero
  refine le_trans ?_ (h.classical hs hB)
  rw [show (0:ℝ) = (S.zero:ℝ) from rfl,h₁,h₂,h₃]
  refine add_le_add (add_le_add ?_ le_rfl) (slice_mono (S.len_nonneg _) (grad_time_le B') _ _)
  exact (slice_mono (S.len_nonneg _) (S.grad_le S.A) _ _).trans (le_add_self.trans le_self_add)

end Labels

end Curvature.Strategy.Slab

namespace Curvature.NormalRecord.Record

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {L : Low p} {μ : Multipliers L} {ε : ℝ}
    (N : Record.{u} μ ε)

/-- The initial inequality (S5) for the arrays `dA`, `dB` and `dTB` of the record. -/
theorem initial_bound : let B := N.datum.framed
    B.leafSize 0 2 (B.d B.pairs) + B.leafSize 0 2 (B.d N.potentials) +
      B.leafSize 0 2 (B.d (B.dt N.potentials)) ≤ ENNReal.ofReal (L.CI * ε) := by
  obtain ⟨s,hs,B,b₁,b₂,h⟩ := N.datum.R.small.initial
  exact h.labels N.datum.R.label hs N.potential fun _ _ _ => rfl

end Curvature.NormalRecord.Record
