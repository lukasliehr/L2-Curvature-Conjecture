import Curvature.Optical.NormalizedPhase.CutCharts
import Curvature.Optical.NormalizedPhase.SliceMetric
import Curvature.Optical.RayChart.Dispersive
import Curvature.Optical.RayChart.Signed
import Curvature.Optical.RayChart.Sphere
import Curvature.Optical.ReferenceCut.Result

/-!
# Estimates and charts from the ray test

Steps 1 and 2 of Theorem `st:active-optical:ray-chart:quantitative`. Every point is reached by a
ray from time zero, so the ray bounds hold at every point and angle of both branches. They give
the diffeomorphisms onto the metric spheres and onto the labels, the charts of the closed cuts and
the dispersive hypotheses. The product is closed or half-open and no continuation is used.
-/

open Filter MeasureTheory Set Manifold Module
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology Matrix.Norms.L2Operator
open scoped RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.NormalizedPhase

open Angular (Sphere Space planeAt)
open NormalData (Event Family Seed Sign Ψ signed plus minus)
open Dispersive (angularD)
open Heat.Plane (X)
open Interval
open Product (cutClock)
open ReferenceCut (Items leafCharts leafDiffeo leafManifold)

attribute [local instance] Time.Domain.charts Time.Domain.manifold leafCharts leafManifold

local notation "A" => Interval.model
local notation "S" => 𝓘(ℝ,Space)

variable {τ m M η : ℝ} {I : Set ℝ} {P : Product τ m I} {U : Family}

/-- The transported null charts of `U = z` and the spatial leaf charts over a closed cut, in the
coordinates of a round orthonormal basis and with comparison constant 2. -/
def CutConclusion (h : Phase P U) (θ : Sphere) (r s : ℝ) : Prop :=
  ∀ a : AngularBasis θ, ∃ Θ : ℝ × PhaseSpace θ → Space,
    SliceDiffeo I (fun p : Event => Ψ U p.1 θ p.2) Θ ∧
      (∀ z : ℝ, ∃ N : ShortNull.Slab A P.field P.clock r s 2,
        N.carrier = {q | P.clock q ∈ Icc r s ∧ U (P.clock q,q.2,θ) = z} ∧
        (∀ q, N.L q = h.family.L q θ) ∧
        ∀ p ∈ ShortNull.Strip r s, incl (N.Ψ p) = (p.1,Θ (p.1,label a (z,p.2)))) ∧
      ∀ t ∈ Icc r s, ∃ e : (ℝ × X) ≃ₘ[ℝ] Space, (∀ z, e z = Θ (t,label a z)) ∧
        (∀ z, U (t,e z,θ) = z.1) ∧ ∀ z w : ℝ × X,
          (2:ℝ)⁻¹ * (w.1^2 + ‖w.2‖^2) ≤ P.h (t,e z) (fderiv ℝ e z w) (fderiv ℝ e z w) ∧
            P.h (t,e z) (fderiv ℝ e z w) (fderiv ℝ e z w) ≤ 2 * (w.1^2 + ‖w.2‖^2)

/-- The estimates and charts of one normalized phase, with `C = 128`. -/
structure Charts (P : Product τ m I) (U : Family) (η : ℝ) : Prop where
  phase : Phase P U
  pointwise : ∀ p ∈ P.slab, ∀ θ,
    |P.b U p θ - 1| + ‖angularD (P.b U p) θ‖ + P.gramDefect U p θ ≤ 128 * η
  sphere : ∀ p ∈ P.slab, (∃ B : Space ≃L[ℝ] Space, ∀ v w, ⟪B v,B w⟫ = P.h p v w) ∧
    ∀ B : Space ≃L[ℝ] Space, (∀ v w, ⟪B v,B w⟫ = P.h p v w) →
      ∃ d : Sphere ≃ₘ^∞⟮𝓡 2,𝓡 2⟯ Sphere, ∀ θ, (d θ).val = B (P.V U p θ)
  chords : ∀ p ∈ P.slab, ∀ θ ν : Sphere,
    (1 - 128 * η) * ‖θ.val - ν.val‖ ≤ P.length p (P.V U p θ - P.V U p ν) ∧
      P.length p (P.V U p θ - P.V U p ν) ≤ (1 + 128 * η) * ‖θ.val - ν.val‖
  transport : ∀ (θ : Sphere) (F G : Event → Space), PrefixFlow I (P.velocity U θ) F G →
    ∀ t ∈ I, ∀ x, Ψ U t θ x = Ψ U 0 θ (G (t,x))
  slices : ∀ (θ : Sphere), ∀ t ∈ I, ∃ e : Space ≃ₘ[ℝ] PhaseSpace θ, ⇑e = Ψ U t θ ∧
    (∀ x v, ‖fderiv ℝ e x v‖ ≤ √(1 + 110 * η) * P.length (t,x) v) ∧
    (∀ y Y, P.length (t,e.symm y) (fderiv ℝ e.symm y Y) ≤ (√(1 - 110 * η))⁻¹ * ‖Y‖) ∧
    ∀ y Y Z, |P.h (t,e.symm y) (fderiv ℝ e.symm y Y) (fderiv ℝ e.symm y Z) - roundLabel Y Z| ≤
      128 * η * ‖Y‖ * ‖Z‖
  cuts : ∀ r s, r < s → Icc r s ⊆ I → (∀ t ∈ Icc r s, ∀ x, P.n (t,x) ≤ 1) →
    ∀ θ, CutConclusion phase θ r s
  dispersive : 128 * η ≤ 1/800 → ∀ K ⊆ I, K.OrdConnected → phase.family.Hypotheses K (1/800)

/-- The estimates at every point of the product from the test on the rays. -/
theorem Phase.pointwise (h : Phase P U) (hη : η ∈ Icc (0:ℝ) (1/1000)) (hr : RayTest P U I η)
    (hi : InitialTest P U η) {p : Event} (hp : p ∈ P.slab) (θ : Sphere) :
    P.gramDefect U p θ ≤ 6 * η ∧ |P.b U p θ - 1| ≤ 4 * η ∧ ‖angularD (P.b U p) θ‖ ≤ 7 * η := by
  obtain ⟨F,G,hF,-⟩ := (Phase.flow.{0} h θ).2
  obtain ⟨t,x⟩ := p
  have hs := hr θ F G hF (G (t,x))
  rw [add_right_comm] at hs
  have he : ray F (G (t,x)) t = (t,x) := Prod.ext rfl (hF.right t hp.1 x)
  have hb := ray_bounds h hF (G (t,x)) hη hs (hi _ θ).1 (hi _ θ).2 t hp.1
  rwa [he] at hb

/-- Steps 1 and 2 for one branch. -/
theorem Phase.charts (h : Phase P U) (hη : η ∈ Icc (0:ℝ) (1/1000)) (hr : RayTest P U I η)
    (hi : InitialTest P U η) (hc : ∀ θ, ∃ e : Space ≃ₘ[ℝ] PhaseSpace θ, ⇑e = Ψ U 0 θ) :
    Charts P U η := by
  have h0 := hη.1
  have hp {p : Event} (hp : p ∈ P.slab) (θ : Sphere) := h.pointwise hη hr hi hp θ
  have hG {p : Event} (hq : p ∈ P.slab) (θ : Sphere) := (hp hq θ).1
  have hb {p : Event} (hq : p ∈ P.slab) (θ : Sphere) :
      |P.b U p θ - 1| + ‖angularD (P.b U p) θ‖ ≤ 11 * η := by linarith [(hp hq θ).2.1,(hp hq θ).2.2]
  have hs (t : ℝ) (ht : t ∈ I) (θ : Sphere) : ∃ e : Space ≃ₘ[ℝ] PhaseSpace θ, ⇑e = Ψ U t θ := by
    obtain ⟨e,he⟩ := hc θ
    obtain ⟨F,G,hF,-⟩ := (Phase.flow.{0} h θ).2
    exact (slice_transport h hF he).2.1 t ht
  have hv {p : Event} (hq : p ∈ P.slab) := Phase.sphere hq h (e := 6*η) (by linarith)
    (by linarith [hη.2]) (hG hq)
  have hch {c : ℝ} (hc : 6 * η ≤ c) : ∀ p ∈ P.slab, ∀ θ ν : Sphere,
      (1 - c) * ‖θ.val - ν.val‖ ≤ P.length p (P.V U p θ - P.V U p ν) ∧
        P.length p (P.V U p θ - P.V U p ν) ≤ (1 + c) * ‖θ.val - ν.val‖ := fun p hq θ ν =>
    ⟨le_trans (by gcongr) ((hv hq).2 θ ν).1,((hv hq).2 θ ν).2.trans (by gcongr)⟩
  refine ⟨h,fun p hq θ => ?_,fun p hq => ⟨Product.exists_isometry hq,(hv hq).1⟩,
    hch (by linarith),fun θ F G hF t ht x => labels_transport h hF ht x,fun θ t ht => ?_,
    fun r s hrs hJ hn θ a => ?_,fun he K hK hI => ?_⟩
  · linarith [hb hq θ,hG hq θ]
  · obtain ⟨e,he⟩ := hs t ht θ
    exact ⟨e,he,slice_metric h ht θ hη e he (fun x => hb ⟨ht,mem_univ _⟩ θ)
      fun x => hG ⟨ht,mem_univ _⟩ θ⟩
  · exact cut_charts h a (hc θ) hJ hrs hn fun t ht e he y Y =>
      slice_comparison h (hJ ht) θ hη e he (fun x => hb ⟨hJ ht,mem_univ _⟩ θ)
        (fun x => hG ⟨hJ ht,mem_univ _⟩ θ) y Y
  · exact h.hypotheses (by norm_num) (by norm_num)
      (fun p hq θ => (hb hq θ).trans (by linarith)) (fun p hq θ => (hG hq θ).trans (by linarith))
      (hch (by linarith)) hs hI hK

/-- The conclusions of the theorem on a product, for both signed phases. -/
structure Conclusions (P : Product τ m I) (a : Seed) (η : ℝ) (u : Sign → Family) : Prop where
  antipodal : ∀ t ∈ I, ∀ x θ, -u minus (t,x,θ) = u plus (t,x,-θ)
  unique : ∀ σ v, SignedPhase P a σ v → ∀ t ∈ I, ∀ x θ, v (t,x,θ) = u σ (t,x,θ)
  charts : ∀ σ, Charts P (scaled σ (u σ)) η
  reference : ∀ {r s : ℝ} (hrs : r < s) (hJ : Icc r s ⊆ I),
    (∀ t ∈ Icc r s, ∀ x, P.n (t,x) ≤ 1) →
    P.lorentzian.toSmoothMetric.VacuumOn {q | P.clock q ∈ Icc r s} →
    (∀ t (ht : t ∈ Icc r s), ∀ x : Space, Initial.trace (P.slice_riemannian (hJ ht))
      (fun x : Space => P.k (t,x) : BilinearField S Space) x = 0) →
    let K := Time.Domain.closedInterval hrs
    let o : K := ⟨r,left_mem_Icc.mpr hrs.le⟩
    Items (P.cutField (K := K) hJ) (P.cutOrientation (K := K) hJ) K (cutClock K) o s
        (ReferenceCut.label (leafDiffeo o) o) ∧
      ∀ t (ht : t ∈ Icc r s) x,
        ReferenceCut.label (leafDiffeo o) o (t,⟨(o,x),rfl⟩) = (⟨t,ht⟩,x)

/-- Steps 1 and 2 of Theorem `st:active-optical:ray-chart:quantitative`. -/
theorem conclusions {a : Seed} (ha : ContMDiff ((S).prod (𝓡 2)) 𝓘(ℝ,ℝ) ∞ a) {A₀ : ℝ}
    (hc : NormalData.ChartBounds a A₀) {u : Sign → Family} (hu : ∀ σ, SignedPhase P a σ (u σ))
    (hM : m ≤ M) (hg : ∀ t ∈ I, ∀ x v, NormalData.bilinear (P.g (t,x)) v v ≤ M * ‖v‖^2)
    (hη : η ∈ Icc (0:ℝ) (1/1000)) {σ₀ : Sign} (hr : RayTest P (scaled σ₀ (u σ₀)) I η)
    (hi : InitialTest P (scaled σ₀ (u σ₀)) η) : Conclusions P a η u where
  antipodal := (hu plus).antipodal (hu minus)
  unique σ _ hv := (hu σ).unique hv
  charts σ := (hu σ).normalized.charts hη (both_tests hu hr hi σ).1 (both_tests hu hr hi σ).2
    ((hu σ).initial_chart ha hc)
  reference hrs hJ hn hR hk := P.reference_cut hrs hJ hM (fun t ht => hg t (hJ ht)) hn hR hk

end Curvature.Optical.NormalizedPhase
