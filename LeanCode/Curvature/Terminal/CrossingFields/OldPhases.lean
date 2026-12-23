import Curvature.Terminal.ReferenceBuffer.Phases

/-!
# The old signed phases on the half-open interval

For Lemma `st:fd198-2:crossing-fields`. Two functions `u_σ` on `[0,T)` that restrict to a pair of
signed phases on a framed product over every `[0,r]`, `0 < r < T`, with the lapse and the metric of
a normal datum and with the initial values `p_σ` are signed phases of this datum on `[0,T)`. A
common chart comparison on the prefixes is one on `[0,T)`. The time derivatives at `t < r` within
`[0,r]` and within `[0,T)` agree, also at the initial cap.
-/

open Filter Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Terminal.CrossingFields

open Angular (Sphere)
open Bel (ChartPoint)
open Harmonic (X)
open Optical (NormalBounds NormalData)
open Optical.Lapse (Framed slab)
open Optical.NormalData (Family Sign Window bilinear signed slice Ψ)
open Strategy.Provisional (PhasePair)

variable {N : NormalBounds}

/-- The pair Q of signed phases on the framed product B over `[0,r]` is the restriction of the two
functions `u_σ`. The product has the lapse and the metric of the datum, and Q has the chart
comparison C. -/
structure IsPhasePrefix (D : NormalData N) (u : Sign → Family) (C : ℝ) {r : ℝ} (B : Framed r)
    (Q : PhasePair B) : Prop where
  lapse : ∀ z ∈ slab r, B.n z = D.n z
  metric : ∀ z ∈ slab r, ∀ v w, B.g z v w = bilinear (D.g z) v w
  phase : ∀ σ, ∀ t ∈ Icc 0 r, ∀ x θ, Q.u σ (t,x,θ) = u σ (t,x,θ)
  comparison : ChartComparison Q C

variable {D : NormalData N} {u : Sign → Family} {T C r : ℝ} {B : Framed r} {Q : PhasePair B}

namespace IsPhasePrefix

variable (H : IsPhasePrefix D u C B Q)
include H

/-- The restriction to one leaf. -/
theorem slice_eq (σ : Sign) {t : ℝ} (ht : t ∈ Icc 0 r) : slice (Q.u σ) t = slice (u σ) t :=
  funext fun q => H.phase σ t ht q.1 q.2

/-- The slice gradients for the two forms of the metric agree. -/
theorem gradient_eq {I : Set ℝ} (hI : Window N.L I) (σ : Sign) {z : ChartPoint} (hz : z ∈ slab r)
    (hz' : z.1 ∈ I) (θ : Sphere) :
    B.product.grad z (fun q => Q.u σ (q.1,q.2,θ)) = D.grad (u σ) z.1 z.2 θ := by
  have h₁ (v : X) : B.g z (B.product.grad z fun q => Q.u σ (q.1,q.2,θ)) v =
      B.g z (D.grad (u σ) z.1 z.2 θ) v := by
    refine (B.product.grad_pair hz.1 _ v).trans ?_
    rw [B.symmetric z hz,H.metric z hz,D.gradient_dual hI hz']
    change (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,ℝ) (fun x => Q.u σ (z.1,x,θ)) z.2 : X →L[ℝ] ℝ) v = _
    rw [mfderiv_eq_fderiv,show (fun x => Q.u σ (z.1,x,θ)) = fun x => u σ (z.1,x,θ) from
      funext fun x => H.phase σ z.1 hz.1 x θ]
    rfl
  have h₂ (v : X) : B.g z ((B.product.grad z fun q => Q.u σ (q.1,q.2,θ)) -
      D.grad (u σ) z.1 z.2 θ) v = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr (h₁ v)
  by_contra hne
  exact ((B.positive hz _ (sub_ne_zero.mpr hne)).trans_eq (h₂ _)).false

/-- Within `[0,T)` and within `[0,r]` the time derivatives at `t < r` agree. -/
theorem time_eq (σ : Sign) {t : ℝ} (ht : t ∈ Ico 0 r) (hr : r < T) (x : X) (θ : Sphere) :
    derivWithin (fun s => u σ (s,x,θ)) (Ico 0 T) t =
      derivWithin (fun s => Q.u σ (s,x,θ)) (Icc 0 r) t := by
  have hs : Ico 0 T =ᶠ[𝓝 t] Icc 0 r := by
    filter_upwards [Iio_mem_nhds ht.2] with y hy
    exact propext ⟨fun h => ⟨h.1,le_of_lt hy⟩,fun h => ⟨h.1,lt_trans hy hr⟩⟩
  rw [derivWithin_congr_set hs]
  exact derivWithin_congr (fun s hs => (H.phase σ s hs x θ).symm)
    (H.phase σ t ⟨ht.1,ht.2.le⟩ x θ).symm

/-- The equation `Tu_σ = -σ|∇u_σ|` within `[0,T)` at the times before r. -/
theorem equation (σ : Sign) (hT : Window N.L (Ico 0 T)) {t : ℝ} (ht : t ∈ Ico 0 r) (hr : r < T)
    (x : X) (θ : Sphere) :
    D.Tu (Ico 0 T) (u σ) t x θ = -σ.val * D.length t x (D.grad (u σ) t x θ) := by
  have ht' : t ∈ Icc 0 r := ⟨ht.1,ht.2.le⟩
  have hz : (t,x) ∈ slab r := ⟨ht',mem_univ _⟩
  have h₁ := Q.equation σ (t,x) ht' θ
  rw [H.gradient_eq hT σ hz (show t ∈ Ico 0 T from ⟨ht.1,ht.2.trans hr⟩) θ] at h₁
  change (B.n (t,x))⁻¹ * derivWithin (fun s => Q.u σ (s,x,θ)) (Icc 0 r) t =
    -σ.val * √(B.g (t,x) (D.grad (u σ) t x θ) (D.grad (u σ) t x θ)) at h₁
  rw [H.lapse _ hz,H.metric _ hz,← H.time_eq σ ht hr x θ] at h₁
  exact h₁

end IsPhasePrefix

/-- **The old phases.** If the functions `u_σ` with `u_σ(0) = p_σ` restrict on every `[0,r]`,
`0 < r < T`, to signed phases of framed products with the lapse and the metric of the datum and
with the chart comparison C, they are signed phases on `[0,T)` with the comparison C. -/
theorem old_phases (hT : T ∈ Ioc 0 N.L)
    (h : ∀ r ∈ Ioo 0 T, ∃ (B : Framed r) (Q : PhasePair B), IsPhasePrefix D u C B Q)
    (h₀ : ∀ σ x θ, u σ (0,x,θ) = signed D.a σ (x,θ)) (σ : Sign) :
    D.Phase σ (Ico 0 T) (u σ) ∧ D.Comparison (Ico 0 T) (u σ) C := by
  have hw : Window N.L (Ico 0 T) := ⟨T,hT.1,hT.2,.inr rfl⟩
  have hp {t : ℝ} (ht : t ∈ Ico 0 T) : ∃ r, t < r ∧ r < T ∧ ∃ (B : Framed r) (Q : PhasePair B),
      IsPhasePrefix D u C B Q := by
    obtain ⟨r,hr,hr'⟩ := exists_between ht.2
    exact ⟨r,hr,hr',h r ⟨ht.1.trans_lt hr,hr'⟩⟩
  refine ⟨D.phase_iff_normal.mpr ⟨hw,fun χ hχ t ht x hx => ?_,funext fun q => h₀ σ q.1 q.2,
    fun t ht x θ => ?_⟩,?_,fun t ht θ x v => ?_⟩
  · obtain ⟨r,hr,-,B,Q,H⟩ := hp ht
    obtain ⟨U,k,ho,hU,hk,he⟩ := Q.smooth σ χ hχ t ⟨ht.1,hr.le⟩ x hx
    refine ⟨U,k,ho,hU,hk,?_⟩
    have hm : Optical.Slab.side (Icc 0 r) Optical.NormalData.Model ∈
        𝓝[Optical.Slab.side (Ico 0 T) Optical.NormalData.Model] (t,χ x) := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_fst continuous_const).mem_nhds hr)] with y hy hy'
        using ⟨⟨hy.1.1,le_of_lt hy'⟩,mem_univ _⟩
    filter_upwards [he.filter_mono (nhdsWithin_le_of_mem hm),hm] with y hy hy'
      using hy.trans (H.phase σ y.1 hy'.1 _ _)
  · obtain ⟨r,hr,hr',B,Q,H⟩ := hp ht
    exact H.equation σ hw ⟨ht.1,hr⟩ hr' x θ
  · obtain ⟨r,-,-,B,Q,H⟩ := hp (t := 0) ⟨le_rfl,hT.1⟩
    exact H.comparison.one_le
  · obtain ⟨r,hr,-,B,Q,H⟩ := hp ht
    have h₁ := H.comparison.compared σ t ⟨ht.1,hr.le⟩ θ x v
    rw [H.metric (t,x) ⟨⟨ht.1,hr.le⟩,mem_univ _⟩] at h₁
    rw [Ψ,H.slice_eq σ ⟨ht.1,hr.le⟩] at h₁
    exact h₁

end Curvature.Terminal.CrossingFields
