import Curvature.Registration.Scalar.Flow.Basic
import Curvature.Geometry.MetricDefinitions.Core
import Curvature.Calculus.Cutoff
import Mathlib.Geometry.Manifold.Algebra.SMul

/-!
# Registration traces and bounded nonlinearities

The choices in `st:registration:reference-setting` use the reference
chart and its unit normal in coordinates. Compact support gives the
global extensions even though the chart map and the normal are smooth
only where they are used. The lower bound for the observer length is
uniform over the entire outer compact set.
-/

open Filter Module Set Metric
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration.Terminal

open Harmonic (X)
open Scalar (Target)

local notation "S" => 𝓘(ℝ,X)
local notation "T" => 𝓘(ℝ,Target)

variable {N : Type*}

def Y₀ (κ : N → ℝ) (ψ : N → Target) (out : Target) (x : N) : Target :=
  κ x • ψ x + (1 - κ x) • out

def Y₁ (κ : N → ℝ) (ψ : N → Target) (ν : Target → Target) (x : N) : Target :=
  κ x • ν (ψ x)

def B (χ : Target → ℝ) (G : Target → Chart.Form Target)
    (x : Target) : Target →L[ℝ] Target →L[ℝ] Target :=
  χ x • Chart.christoffel G x

variable {V U₁ Q₂ : Set Target} {χ : Target → ℝ}
    {G : Target → Chart.Form Target} {ν : Target → Target}

section Traces

variable [TopologicalSpace N] [ChartedSpace X N] {U D : Set N}
    {κ : N → ℝ} {ψ : N → Target} {out : Target}

/-- Global smoothness of a cutoff product. The function multiplied
by the cutoff is unconstrained off its open domain. -/
theorem smooth_smul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {M : Type*}
    [TopologicalSpace M] [ChartedSpace E M] {W : Set M} {η : M → ℝ} {f : M → F}
    (ho : IsOpen W) (hη : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ η)
    (hs : tsupport η ⊆ W) (hf : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f W) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ (fun x => η x • f x) := by
  intro x
  by_cases hx : x ∈ tsupport η
  · exact (hη x).smul (hf.contMDiffAt (ho.mem_nhds (hs hx)))
  apply (contMDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
  filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hx] with y hy
  rw [image_eq_zero_of_notMem_tsupport hy,zero_smul]

theorem Y₀_smooth (ho : IsOpen U) (hκ : ContMDiff S 𝓘(ℝ,ℝ) ∞ κ)
    (hs : tsupport κ ⊆ U) (hp : ContMDiffOn S T ∞ ψ U) :
    ContMDiff S T ∞ (Y₀ κ ψ out) :=
  (smooth_smul ho hκ hs hp).add ((contMDiff_const.sub hκ).smul contMDiff_const)

theorem Y₁_smooth (ho : IsOpen U) (hκ : ContMDiff S 𝓘(ℝ,ℝ) ∞ κ)
    (hs : tsupport κ ⊆ U) (hp : ContMDiffOn S T ∞ ψ U) (hm : MapsTo ψ U V)
    (hn : ContDiffOn ℝ ∞ ν V) :
    ContMDiff S T ∞ (Y₁ κ ψ ν) :=
  smooth_smul ho hκ hs ((contMDiffOn_iff_contDiffOn.mpr hn).comp hp hm)

section Values

omit [ChartedSpace X N]

theorem Y₀_out (hs : tsupport κ ⊆ U) {x : N} (hx : x ∉ U) :
    Y₀ κ ψ out x = out := by
  simp [Y₀,image_eq_zero_of_notMem_tsupport (mt (@hs x) hx)]

theorem Y₁_out (hs : tsupport κ ⊆ U) {x : N} (hx : x ∉ U) :
    Y₁ κ ψ ν x = 0 := by
  simp [Y₁,image_eq_zero_of_notMem_tsupport (mt (@hs x) hx)]

omit [TopologicalSpace N] in
theorem traces_eq {x : N} (hx : κ x = 1) :
    Y₀ κ ψ out x = ψ x ∧ Y₁ κ ψ ν x = ν (ψ x) := by
  simp [Y₀,Y₁,hx]

theorem traces_near (hk : ∀ᶠ x in 𝓝ˢ D, κ x = 1) :
    Y₀ κ ψ out =ᶠ[𝓝ˢ D] ψ ∧ Y₁ κ ψ ν =ᶠ[𝓝ˢ D] ν ∘ ψ :=
  ⟨hk.mono fun _ hx => (traces_eq (ν := ν) hx).1,
    hk.mono fun _ hx => (traces_eq (out := out) hx).2⟩

theorem traces_on (hk : ∀ᶠ x in 𝓝ˢ D, κ x = 1) (hd : D ⊆ U)
    (hp : ∀ x ∈ U, ψ x 0 = 0) {x : N} (hx : x ∈ D) :
    Y₀ κ ψ out x = Einstein.point 0 (Einstein.spacePart (ψ x)) ∧
      Y₁ κ ψ ν x = ν (ψ x) := by
  have he : κ x = 1 := show x ∈ {y | κ y = 1} from
    mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp hk x hx)
  obtain ⟨h₀,h₁⟩ := traces_eq (ψ := ψ) (out := out) (ν := ν) he
  rw [h₀,← hp x (hd hx),Einstein.point_spacePart]
  exact ⟨rfl,h₁⟩

theorem Y₁_compact (hk : HasCompactSupport κ) : HasCompactSupport (Y₁ κ ψ ν) :=
  hk.smul_right (f' := ν ∘ ψ)

end Values

theorem Y₁_bound (ho : IsOpen U) (hκ : ContMDiff S 𝓘(ℝ,ℝ) ∞ κ)
    (hk : HasCompactSupport κ) (hs : tsupport κ ⊆ U)
    (hp : ContMDiffOn S T ∞ ψ U) (hm : MapsTo ψ U V) (hn : ContDiffOn ℝ ∞ ν V) :
    ∃ C : ℝ, ∀ x, ‖Y₁ κ ψ ν x‖ ≤ C :=
  (Y₁_smooth ho hκ hs hp hm hn).continuous.bounded_above_of_compact_support (Y₁_compact hk)

end Traces

theorem B_smooth (hg : Chart.IsMetricOn G V) (hc : ContDiff ℝ ∞ χ)
    (hs : tsupport χ ⊆ V) : ContDiff ℝ ∞ (B χ G) :=
  contMDiff_iff_contDiff.mp (smooth_smul hg.isOpen hc.contMDiff hs
    (contMDiffOn_iff_contDiffOn.mpr hg.smooth_christoffel))

theorem B_out (hs : tsupport χ ⊆ V) {x : Target} (hx : x ∉ V) :
    B χ G x = 0 := by
  rw [B,image_eq_zero_of_notMem_tsupport (mt (@hs x) hx)]
  exact zero_smul ℝ (Chart.christoffel G x)

theorem B_eq (hc : EqOn χ 1 U₁) : EqOn (B χ G) (Chart.christoffel G) U₁ := by
  intro x hx
  simp [B,hc hx]

theorem B_compact (hk : HasCompactSupport χ) : HasCompactSupport (B χ G) :=
  hk.smul_right (f' := Chart.christoffel G)

private theorem cut_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Target → E} (hk : HasCompactSupport χ) (hf : Continuous (fun x => χ x • f x)) :
    ∃ C : ℝ, ∀ x, ‖χ x • f x‖ ≤ C :=
  hf.bounded_above_of_compact_support (hk.smul_right (f' := f))

theorem B_bound (hg : Chart.IsMetricOn G V) (hc : ContDiff ℝ ∞ χ)
    (hk : HasCompactSupport χ) (hs : tsupport χ ⊆ V) :
    ∃ C : ℝ, ∀ x, ‖B χ G x‖ ≤ C :=
  cut_bound (f := Chart.christoffel G) hk (B_smooth hg hc hs).continuous

/-- The length measured by the positive observer form of the reference normal. -/
def observerLength (G : Target → Chart.Form Target) (ν : Target → Target)
    (x w : Target) : ℝ :=
  Real.sqrt (Observer.form (G x).toBilinForm (ν x) w w)

theorem observerLength_eq (x w : Target) :
    observerLength G ν x w = Real.sqrt (G x w w + 2 * G x w (ν x) * G x w (ν x)) := by
  rw [observerLength,Observer.form_apply]
  rfl

theorem observerLength_smul (x w : Target) {r : ℝ} (hr : 0 ≤ r) :
    observerLength G ν x (r • w) = r * observerLength G ν x w := by
  rw [observerLength,observerLength,map_smul (Observer.form _ _),LinearMap.smul_apply,map_smul,
    smul_eq_mul,smul_eq_mul,← mul_assoc,← sq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hr]

theorem observerLength_continuous (hg : Chart.IsMetricOn G V) (hn : ContDiffOn ℝ ∞ ν V) :
    ContinuousOn (fun p : Target × Target => observerLength G ν p.1 p.2)
      (V ×ˢ univ) := by
  have hw : ContinuousOn (fun p : Target × Target => p.2) (V ×ˢ univ) :=
    continuous_snd.continuousOn
  have hh := hg.smooth.continuousOn.comp continuous_fst.continuousOn
    (show MapsTo Prod.fst (V ×ˢ (univ : Set Target)) V from fun _ hp => hp.1)
  have hy := hn.continuousOn.comp continuous_fst.continuousOn
    (show MapsTo Prod.fst (V ×ˢ (univ : Set Target)) V from fun _ hp => hp.1)
  have hh' := hh.clm_apply hw
  have hv := hh'.clm_apply hy
  simp only [observerLength_eq]
  exact ((hh'.clm_apply hw).add ((continuousOn_const.mul hv).mul hv)).sqrt

/-- An isometric tangent coordinate map transports the ambient Lorentz
frame. The real model dimension follows from the coordinate isomorphism. -/
theorem frame_of_isometry {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I 1 M] {g : BilinearField I M}
    {p : M} {x : Target} {L : TangentSpace I p →L[ℝ] Target}
    (hg : IsLorentzian I g) (hi : L.IsInvertible)
    (he : ∀ u v, G x (L u) (L v) = g p u v) :
    ∃ b : Basis (Fin 4) ℝ Target, Observer.LorentzFrame (G x).toBilinForm b 0 := by
  obtain ⟨d,hd⟩ := hi
  obtain ⟨b,hb⟩ := hg.frame p
  have hn : finrank ℝ E = 4 := by
    rw [← tangent_finrank (I := I) p,d.toLinearEquiv.finrank_eq]
    simp [Target,Einstein.X,Sobolev.Domain]
  let e := finCongr hn
  refine ⟨(b.reindex e).map d.toLinearEquiv,fun i j => ?_⟩
  have he' : e ⟨0, by omega⟩ = (0 : Fin 4) := rfl
  rw [ContinuousLinearMap.toBilinForm_apply,Basis.map_apply,Basis.map_apply]
  change G x (d.toContinuousLinearMap _) (d.toContinuousLinearMap _) = _
  rw [hd,he,Basis.reindex_apply,Basis.reindex_apply]
  exact (hb _ _).trans (by simp only [Equiv.apply_eq_iff_eq,Equiv.symm_apply_eq,he'])

theorem observer_lower (hg : Chart.IsMetricOn G V) (hn : ContDiffOn ℝ ∞ ν V)
    (hu : ∀ x ∈ V, G x (ν x) (ν x) = -1)
    (hf : ∀ x ∈ V, ∃ b : Basis (Fin 4) ℝ Target, Observer.LorentzFrame (G x).toBilinForm b 0)
    (hk : IsCompact Q₂) (hs : Q₂ ⊆ V) :
    ∃ m : ℝ, 0 < m ∧ (Q₂ = ∅ → m = 1) ∧
      ∀ x ∈ Q₂, ∀ w, m * ‖w‖ ≤ observerLength G ν x w := by
  rcases Q₂.eq_empty_or_nonempty with h|h
  · exact ⟨1,zero_lt_one,fun _ => rfl,fun x hx => (h ▸ hx : x ∈ (∅ : Set Target)).elim⟩
  let K := Q₂ ×ˢ sphere (0 : Target) 1
  have hc : IsCompact K := hk.prod (isCompact_sphere _ _)
  have he : K.Nonempty := h.prod (NormedSpace.sphere_nonempty.mpr zero_le_one)
  have ht := (observerLength_continuous hg hn).mono (show K ⊆ V ×ˢ univ from
    fun _ hp => ⟨hs hp.1,mem_univ _⟩)
  obtain ⟨z,hz,hmin⟩ := hc.exists_isMinOn he ht
  have hz' := hs hz.1
  obtain ⟨b,hb⟩ := hf _ hz'
  have hp := hb.observer_pos (hg.symm _ hz') (hu _ hz')
    (ne_zero_of_mem_unit_sphere ⟨z.2,hz.2⟩)
  refine ⟨observerLength G ν z.1 z.2,Real.sqrt_pos.mpr hp,
    fun hq => (h.ne_empty hq).elim,fun x hx w => ?_⟩
  by_cases hw : w = 0
  · rw [hw,norm_zero,mul_zero]
    exact Real.sqrt_nonneg _
  let u := ‖w‖⁻¹ • w
  have hp' := norm_pos_iff.mpr hw
  have hu' : ‖u‖ = 1 := by
    rw [show u = _ from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp'),
      inv_mul_cancel₀ hp'.ne']
  have hm := hmin (show (x,u) ∈ K from ⟨hx,mem_sphere_zero_iff_norm.mpr hu'⟩)
  have hw' : ‖w‖ • u = w := smul_inv_smul₀ hp'.ne' _
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left hm hp'.le).trans_eq
    ((observerLength_smul x u hp'.le).symm.trans (congrArg (observerLength G ν x) hw'))

/-- A common velocity cutoff for all the initial data and all
future unit vectors in the specified tilt range. -/
structure Choice (G : Target → Chart.Form Target) (ν : Target → Target)
    (Q₂ : Set Target) (Y₁ : N → Target) where
  m : ℝ
  R : ℝ
  ζ : Target → ℝ
  positive : 0 < m
  empty : Q₂ = ∅ → m = 1
  observer : ∀ x ∈ Q₂, ∀ w, m * ‖w‖ ≤ observerLength G ν x w
  radius : 7 / m ≤ R
  terminal : ∀ x, ‖Y₁ x‖ ≤ R
  smooth : ContDiff ℝ ∞ ζ
  compact : HasCompactSupport ζ
  range : ∀ w, ζ w ∈ Icc 0 1
  one : EqOn ζ 1 (closedBall 0 R)

theorem choice {Y₁ : N → Target} (hg : Chart.IsMetricOn G V) (hn : ContDiffOn ℝ ∞ ν V)
    (hu : ∀ x ∈ V, G x (ν x) (ν x) = -1)
    (hf : ∀ x ∈ V, ∃ b : Basis (Fin 4) ℝ Target, Observer.LorentzFrame (G x).toBilinForm b 0)
    (hk : IsCompact Q₂) (hs : Q₂ ⊆ V) (hb : ∃ C : ℝ, ∀ x, ‖Y₁ x‖ ≤ C) :
    Nonempty (Choice G ν Q₂ Y₁) := by
  obtain ⟨m,hm,he,hl⟩ := observer_lower hg hn hu hf hk hs
  obtain ⟨C,hC⟩ := hb
  let R := max (7 / m) C
  obtain ⟨ζ,hζ,hk',hr,h₁,_⟩ := smooth_compact_cutoff isOpen_univ
    (isCompact_closedBall (0 : Target) R) (subset_univ _)
  exact ⟨m,R,ζ,hm,he,hl,le_max_left _ _,fun x => (hC x).trans (le_max_right _ _),
    hζ,hk',hr,h₁⟩

namespace Choice

variable {Y₁ : N → Target} (c : Choice G ν Q₂ Y₁)

def A (w : Target) : Target := c.ζ w • w

theorem A_smooth : ContDiff ℝ ∞ c.A := c.smooth.smul contDiff_id

theorem A_compact : HasCompactSupport c.A := c.compact.smul_right (f' := id)

theorem A_bound : ∃ C : ℝ, ∀ w, ‖c.A w‖ ≤ C :=
  c.A_smooth.continuous.bounded_above_of_compact_support c.A_compact

theorem A_eq {w : Target} (hw : ‖w‖ ≤ c.R) : c.A w = w := by
  have he : c.ζ w = 1 := c.one (mem_closedBall_zero_iff.mpr hw)
  rw [A,he,one_smul]

theorem A_Y₁ (x : N) : c.A (Y₁ x) = Y₁ x := c.A_eq (c.terminal x)

theorem A_unit {x w : Target} (hx : x ∈ Q₂) (hu : G x w w = -1)
    (hf : G x w (ν x) ≤ 0) (ht : -G x w (ν x) ≤ 5) : c.A w = w := by
  have hh : observerLength G ν x w ≤ 7 := by
    rw [observerLength_eq,hu,Real.sqrt_le_iff]
    refine ⟨by norm_num,?_⟩
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 5 + G x w (ν x) by linarith)
      (show G x w (ν x) - 5 ≤ 0 by linarith)]
  apply c.A_eq
  apply le_trans _ c.radius
  rw [le_div_iff₀ c.positive,mul_comm]
  exact (c.observer x hx w).trans hh

end Choice

end Curvature.Registration.Terminal
