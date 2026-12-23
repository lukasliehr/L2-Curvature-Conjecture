import Curvature.Coulomb.Restart.GaugeEquation

/-!
# The translated fixed points

For Lemma `st:fd043-1:window-implicit`. Let `u(t)` be fixed points of the gauge maps of a normal
window that lie strictly inside a ball on which the gauge maps are Lipschitz with constant `3/8`.
Then `(t,z) ↦ τ_z u(t)` is smooth on `[a,b] × ℝ³` with values in `X`. Near `(s,0)` it agrees with
`M(τ_z p_t)`, where `M` is the smooth solution of the implicit equation on the leaf `s` and
`p_t = (q_t,Γ(t))`. No continuity of `u` is assumed.
-/

open Filter MeasureTheory Set NormedSpace
open scoped ENNReal ContDiff Topology BoundedContinuousFunction RealInnerProductSpace
open scoped Matrix Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb

open Harmonic (X)
open Elliptic (H1 Form L2Field)
open Connection.Buffer (Cb)
open Window (EquivalentNorm)
open Shift

section Abstract

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Fixed points in a ball on which the map is a contraction agree. -/
theorem fixed_unique (N : EquivalentNorm V) {F : V → V} {r q : ℝ} (hq : q < 1)
    (hL : ∀ v w, N.size v ≤ r → N.size w ≤ r → N.size (F v - F w) ≤ q * N.size (v - w))
    {v w : V} (hv : N.size v ≤ r) (hw : N.size w ≤ r) (h : v = F v) (h' : w = F w) : v = w := by
  have h₁ := hL v w hv hw
  rw [← h, ← h'] at h₁
  have h₂ := N.nonneg (v - w)
  have h₃ : N.size (v - w) = 0 := by nlinarith
  exact sub_eq_zero.mp (N.eq_zero.mp h₃)

/-- Local smoothness of the orbit of a family that agrees with a smooth solution map. -/
theorem orbit_congr {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {J : Set (ℝ × X)}
    {σ : X → V →ₗᵢ[ℝ] V} (hσ : ∀ z v, σ z (σ (-z) v) = v) (h₀ : ∀ v, σ 0 v = v)
    {p : ℝ × X → P} {M : P → V} {u : ℝ → V} {s : ℝ} (hp : ContDiffWithinAt ℝ ∞ p J (s, 0))
    (hM : ContDiffAt ℝ ∞ M (p (s, 0))) (hu : M (p (s, 0)) = u s)
    (he : ∀ᶠ y in 𝓝[J] (s, 0), σ (-y.2) (M (p y)) = u y.1) :
    ContDiffWithinAt ℝ ∞ (fun y : ℝ × X => σ y.2 (u y.1)) J (s, 0) := by
  refine (hM.comp_contDiffWithinAt (s, 0) hp).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [he] with y hy
    rw [← hy, hσ]
    rfl
  · exact (h₀ (u s)).trans hu.symm

/-- Smoothness at the origin of the translations implies smoothness everywhere. -/
theorem orbit_everywhere {I : Set ℝ} {σ : X → V →ₗᵢ[ℝ] V}
    (hσ : ∀ y z v, σ y (σ z v) = σ (y + z) v) {u : ℝ → V} {s : ℝ}
    (h : ContDiffWithinAt ℝ ∞ (fun y : ℝ × X => σ y.2 (u y.1)) (I ×ˢ univ) (s, 0)) (z : X) :
    ContDiffWithinAt ℝ ∞ (fun y : ℝ × X => σ y.2 (u y.1)) (I ×ˢ univ) (s, z) := by
  have h₁ : ContDiffWithinAt ℝ ∞ (fun y : ℝ × X => (y.1, y.2 - z)) (I ×ˢ univ) (s, z) :=
    (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)).contDiffWithinAt
  have h₂ : ContDiffWithinAt ℝ ∞ (fun y : ℝ × X => σ y.2 (u y.1)) (I ×ˢ univ)
      ((fun y : ℝ × X => (y.1, y.2 - z)) (s, z)) := by
    change ContDiffWithinAt ℝ ∞ (fun y : ℝ × X => σ y.2 (u y.1)) (I ×ˢ univ) (s, z - z)
    rwa [sub_self]
  have h₃ := h₂.comp (s, z) h₁ (show MapsTo (fun y : ℝ × X => (y.1, y.2 - z)) (I ×ˢ univ)
    (I ×ˢ univ) from fun y hy => ⟨hy.1, mem_univ _⟩)
  refine ((σ z).toContinuousLinearMap.contDiff.contDiffAt.comp_contDiffWithinAt (s, z) h₃).congr
    (fun y _ => ?_) ?_
  · change σ y.2 (u y.1) = σ z (σ (y.2 - z) (u y.1))
    rw [hσ, add_sub_cancel]
  · change σ z (u s) = σ z (σ (z - z) (u s))
    rw [hσ, add_sub_cancel]

/-- A strict bound for a continuous function on `[a,b] × V` persists near a point. -/
theorem strict_eventually {Y : Type*} [TopologicalSpace Y] {a b : ℝ} {f : Icc a b × Y → ℝ}
    (hf : Continuous f) {s : ℝ} (hs : s ∈ Icc a b) {v₀ : Y} {r : ℝ} (h : f (⟨s, hs⟩, v₀) < r) :
    ∀ᶠ p : ℝ × Y in 𝓝 (s, v₀), ∀ ht : p.1 ∈ Icc a b, f (⟨p.1, ht⟩, p.2) < r := by
  have hm : {p : Icc a b × Y | f p < r} ∈ 𝓝 ((⟨s, hs⟩, v₀) : Icc a b × Y) :=
    (isOpen_lt hf continuous_const).mem_nhds h
  obtain ⟨U, hU, W, hW, hUW⟩ := mem_nhds_prod_iff.mp hm
  obtain ⟨U₀, hU₀, hU'⟩ := (mem_nhds_subtype _ _ _).mp hU
  filter_upwards [prod_mem_nhds hU₀ hW] with p hp ht
  exact hUW (show ((⟨p.1, ht⟩, p.2) : Icc a b × Y) ∈ U ×ˢ W from
    ⟨hU' (show (⟨p.1, ht⟩ : Icc a b) ∈ Subtype.val ⁻¹' U₀ from hp.1), hp.2⟩)

/-- The local argument for a family of fixed points `u(t)`. The solution `M` of the implicit
equation at the base point is translated back and identified with `u(t)`. -/
theorem orbit_implicit [CompleteSpace V] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [CompleteSpace P] (N : EquivalentNorm V) {σ : X → V →ₗᵢ[ℝ] V}
    (hσ : ∀ y z v, σ y (σ z v) = σ (y + z) v) (h₀ : ∀ v, σ 0 v = v)
    (hc : ∀ v, Continuous fun z => σ z v) {J : Set ℝ} {s : ℝ} {p : ℝ × X → P}
    (hp : ContDiffWithinAt ℝ ∞ p (J ×ˢ univ) (s, 0)) {Ψ : P × V → V} (hΨ : ContDiff ℝ ∞ Ψ)
    {F : V → V} (hF : ∀ v, Ψ (p (s, 0), v) = v - F v) {u : ℝ → V} (hu : u s = F (u s))
    {r q : ℝ} (hr : N.size (u s) < r) (hq : 0 ≤ q) (hq₁ : q < 1)
    (hL : ∀ v w, N.size v ≤ r → N.size w ≤ r → N.size (F v - F w) ≤ q * N.size (v - w))
    {G : ℝ → V → Prop} (hG : ∀ᶠ y : ℝ × V in 𝓝 (s, u s), y.1 ∈ J → G y.1 y.2)
    (hi : ∀ t ∈ J, ∀ z v, Ψ (p (t, z), v) = 0 → G t (σ (-z) v) → σ (-z) v = u t) :
    ContDiffWithinAt ℝ ∞ (fun y : ℝ × X => σ y.2 (u y.1)) (J ×ˢ univ) (s, 0) := by
  obtain ⟨M, hM, hM₀, he⟩ := implicit_solution N hΨ hF hu hr hq hq₁ hL
  have ht : Tendsto p (𝓝[J ×ˢ univ] (s, 0)) (𝓝 (p (s, 0))) := hp.continuousWithinAt
  have hz : Tendsto (fun y : ℝ × X => -y.2) (𝓝[J ×ˢ univ] (s, 0)) (𝓝 0) :=
    ((continuous_snd.neg : Continuous fun y : ℝ × X => -y.2).tendsto' (s, 0) 0
      neg_zero).mono_left nhdsWithin_le_nhds
  have hw : Tendsto (fun y : ℝ × X => σ (-y.2) (M (p y))) (𝓝[J ×ˢ univ] (s, 0)) (𝓝 (u s)) := by
    have h := isometry_tendsto σ hc hz (hM.continuousAt.tendsto.comp ht)
    rwa [h₀, hM₀] at h
  have h₁ : Tendsto (fun y : ℝ × X => y.1) (𝓝[J ×ˢ univ] (s, 0)) (𝓝 s) :=
    (continuous_fst.tendsto (s, (0:X))).mono_left nhdsWithin_le_nhds
  refine orbit_congr (fun z v => ?_) h₀ hp hM hM₀ ?_
  · rw [hσ, add_neg_cancel, h₀]
  · filter_upwards [ht.eventually he, (h₁.prodMk_nhds hw).eventually hG, self_mem_nhdsWithin]
      with y h₃ h₄ hy
    exact hi y.1 hy.1 y.2 (M (p y)) h₃ (h₄ hy.1)

end Abstract

namespace WindowData

variable {a b C_S K C_A : ℝ} (D : WindowData a b C_S K C_A)

/-- The flux coefficient of the leaves as a path in `C_b¹`. -/
def fluxClass : ℝ → Cb 1 Mat₃ := (D.flux_path 1).choose

theorem fluxClass_eq {t : ℝ} (ht : t ∈ Icc a b) :
    (D.regularLeaf ht).coefficient = D.fluxClass t := rfl

/-- The translated coefficients `τ_z p_t` with `p_t = (q_t,Γ(t))`. -/
def coefficients (y : ℝ × X) : Cb 1 Mat₃ × SkewH :=
  (shiftC 1 y.2 (D.fluxClass y.1), shiftH y.2 (D.connectionClass y.1))

theorem coefficients_smooth : ContDiffOn ℝ ∞ D.coefficients (Icc a b ×ˢ univ) :=
  (bounded_orbit D.flux_path (D.flux_path 1).choose_spec.2).prodMk
    (sobolev_orbit D.skew_path fun _ ht => D.connectionClass_value ht)

theorem coefficients_zero (t : ℝ) : D.coefficients (t, 0) = (D.fluxClass t, D.connectionClass t) :=
  Prod.ext (shiftC_zero (D.fluxClass t)) (shiftH_origin (D.connectionClass t))

/-- The inverse flux coefficient of a leaf. -/
theorem exists_inverse {t : ℝ} (ht : t ∈ Icc a b) : ∃ q' : Cb 1 Mat₃,
    (∀ x, Cb.field q' x * Cb.field (D.regularLeaf ht).coefficient x = 1) ∧
      ∀ x, Cb.field (D.regularLeaf ht).coefficient x * Cb.field q' x = 1 := by
  obtain ⟨F, -, hF⟩ := D.flux_inverse_path 1
  refine ⟨F t, fun x => ?_, fun x => ?_⟩
  · rw [hF t ht, (D.regularLeaf ht).coefficient_eq]
    exact (flux_mul_inverse (D.riemannian ht) x).2
  · rw [hF t ht, (D.regularLeaf ht).coefficient_eq]
    exact (flux_mul_inverse (D.riemannian ht) x).1

variable {u : ℝ → SkewX} {r : ℝ}
    (hfix : ∀ t (ht : t ∈ Icc a b), u t = (D.regularLeaf ht).gaugeMap (D.connectionClass t) (u t))
    (hsize : ∀ t (ht : t ∈ Icc a b), ((D.leaf ht).normX Skew₃).size (u t) < r)
    (hlip : ∀ t (ht : t ∈ Icc a b) (v w : SkewX), ((D.leaf ht).normX Skew₃).size v ≤ r →
      ((D.leaf ht).normX Skew₃).size w ≤ r → ((D.leaf ht).normX Skew₃).size
        ((D.regularLeaf ht).gaugeMap (D.connectionClass t) v -
          (D.regularLeaf ht).gaugeMap (D.connectionClass t) w) ≤
            3 / 8 * ((D.leaf ht).normX Skew₃).size (v - w))
include hfix hsize hlip

theorem orbit_local {s : ℝ} (hs : s ∈ Icc a b) :
    ContDiffWithinAt ℝ ∞ (fun y : ℝ × X => shiftX y.2 (u y.1)) (Icc a b ×ˢ univ) (s, 0) := by
  obtain ⟨q', h₁, h₂⟩ := D.exists_inverse hs
  refine orbit_implicit (V := SkewX) (P := Cb 1 Mat₃ × SkewH) ((D.regularLeaf hs).normX Skew₃)
    (σ := shiftX) shiftX_shiftX shiftX_zero shiftX_continuous (p := D.coefficients)
    (D.coefficients_smooth (s, 0) ⟨hs, mem_univ _⟩) ((D.regularLeaf hs).defect_smooth q')
    (F := (D.regularLeaf hs).gaugeMap (D.connectionClass s)) (fun v => ?_) (hfix s hs)
    (hsize s hs) (q := 3 / 8) (by norm_num) (by norm_num) (hlip s hs)
    (G := fun t v => ∀ ht : t ∈ Icc a b, ((D.leaf ht).normX Skew₃).size v < r) ?_
    fun t ht z v h₃ h₄ => ?_
  · exact (congrArg (fun p => (D.regularLeaf hs).defect q' (p, v)) (D.coefficients_zero s)).trans
      ((D.regularLeaf hs).defect_coefficient h₁ (D.connectionClass s) v)
  · exact (strict_eventually (Y := SkewX) (D.normX_continuous Skew₃) hs (hsize s hs)).mono
      fun y hy _ => hy
  · have h₅ := ((D.regularLeaf hs).defect_zero h₂ h₃).back
    have h₆ := ((D.regularLeaf ht).fixed_iff (D.connectionClass t) _).mpr h₅
    exact fixed_unique (V := SkewX) ((D.leaf ht).normX Skew₃) (by norm_num) (hlip t ht)
      (h₄ ht).le (hsize t ht).le h₆ (hfix t ht)

/-- The translations of the fixed points depend smoothly on time and on the translation. -/
theorem orbit_smooth :
    ContDiffOn ℝ ∞ (fun y : ℝ × X => shiftX y.2 (u y.1)) (Icc a b ×ˢ univ) := fun y hy =>
  orbit_everywhere (V := SkewX) (σ := shiftX) shiftX_shiftX
    (D.orbit_local hfix hsize hlip hy.1) y.2

end WindowData
end Curvature.Coulomb
