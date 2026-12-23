import Curvature.Coulomb.Restart.Overlap.Agreement

/-!
# The normalized frame continues the old Coulomb frame

The statement of Corollary `st:coulomb-restart:smooth-family:overlap`. The agreement on `[a,s)`
comes from `leaf_agreement`. The window theorem gives the smoothness of `E exp Φ(g,E)` on
`[a,b] × ℝ³`. The two frames agree on an initial interval, so all derivatives within the two slabs
agree at the initial time.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb.Overlap

open Connection (Setting)
open Connection.Temporal (SlabFrame shapeTrace)
open Harmonic (X volumeMeasure)
open Optical
open Optical.NormalData (Event)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock)
open Restart (spatialArray)

local notation "I" => 𝓘(ℝ, X)
local notation "A" => Optical.NormalizedPhase.Interval.model

attribute [local instance] Time.Domain.charts Time.Domain.manifold

variable {a b s C_S K C_A : ℝ}

/-- The connection setting of `(T,e₁,e₂,e₃)` for a smooth orthonormal frame `e` of the slices over
`[a,s)`, in the restriction of the maximal product of the window. -/
abbrev oldSetting (D : WindowData a b C_S K C_A) (hs : s ∈ Ioo a b)
    (hm : ∀ p ∈ (D.slab (hs.1.trans hs.2)).slab, shapeTrace (D.slab (hs.1.trans hs.2)) p = 0)
    {e : Fin 3 → Event → X} (he : SlabFrame (oldSlab D hs) e) :
    Setting A (oldSlab D hs).field (cutClock (prior hs.1)) :=
  he.setting (maximal_shorter _ (prior_subset hs) hm)

/-- Near the initial time the two slabs coincide. -/
theorem initial_slab (hs : s ∈ Ioo a b) (x : X) :
    (Icc a b ×ˢ univ : Set Event) =ᶠ[𝓝 (a,x)] Ico a s ×ˢ univ := by
  filter_upwards [(isOpen_Iio.preimage continuous_fst).mem_nhds (show (a,x).1 ∈ Iio s from hs.1)]
    with z hz
  exact propext ⟨fun h => ⟨⟨h.1.1, hz⟩, h.2⟩, fun h => ⟨⟨h.1.1, h.1.2.le.trans hs.2.le⟩, h.2⟩⟩

/-- **Corollary** `st:coulomb-restart:smooth-family:overlap`. Let `C_* > 0` and
`η₀ = min{1/2, γ₀(C_S,K)/(1 + C_*)}`. On a normal Coulomb window over `[a,b]` with the constants
`C_S, K, C_A`, a maximal product and `‖Γ(t)‖_{H¹_ext(g(t))} ≤ γ₀(C_S,K)` for all `t`, let
`a < s < b` and let `e` be a smooth adapted Coulomb frame over `[a,s)` for the restriction of the
product. Let the frame `E` of the window be the Fermi transport of `e` from the initial leaf.
If the spatial and temporal connection arrays `A`, `A₀` of `e` satisfy
`sup (‖A(t)‖₂ + ‖dA(t)‖₂) ≤ η ≤ η₀` and `sup ‖A₀(t)‖₄ < ∞` over `[a,s)`, then the normalized frame
`E(t) exp Φ(g(t),E(t))` equals `e(t)` pointwise for `a ≤ t < s`. It is a smooth orthonormal frame
on all of `[a,b] × ℝ³`, with weakly divergence-free external connection on every leaf, with the
orientation of `e` at the initial time and with all derivatives of `e` there. -/
theorem fermi_overlap {Cst : ℝ} (hCst : 0 < Cst) (D : WindowData a b C_S K C_A) (hs : s ∈ Ioo a b)
    (hm : ∀ p ∈ (D.slab (hs.1.trans hs.2)).slab, shapeTrace (D.slab (hs.1.trans hs.2)) p = 0)
    (hΓ : ∀ t (ht : t ∈ Icc a b), D.connectionNorm ht ≤ windowThreshold C_S K)
    {e : Fin 3 → Event → X} (he : SlabFrame (oldSlab D hs) e)
    (hc : (oldSetting D hs hm he).Coulomb)
    (hF : ∀ i, Leaf.Fermi (D.slab (hs.1.trans hs.2)) (Leaf.lift (D.E i)))
    (hi : ∀ i x, D.E i (a,x) = e i (a,x))
    {η : ℝ} (hη : η ∈ Icc 0 (tolerance C_S K Cst))
    (hA : ⨆ r : prior hs.1,
      (eLpNorm (spatialArray (oldSetting D hs hm he) (slice r)) 2
          (volumeMeasure (D.riemannian (prior_mem hs r))) +
        eLpNorm (length (D.riemannian (prior_mem hs r))
          (differential (spatialArray (oldSetting D hs hm he) (slice r)))) 2
            (volumeMeasure (D.riemannian (prior_mem hs r)))) ≤ ENNReal.ofReal η)
    (hA₀ : ⨆ r : prior hs.1, eLpNorm (fun x : X => (oldSetting D hs hm he).temporalA (slice r x)) 4
      (volumeMeasure (D.riemannian (prior_mem hs r))) < ⊤) :
    (∀ t ∈ Ico a s, ∀ j x, D.normalizedFrame t j x = e j (t,x)) ∧
    (∀ j, Slab.Smooth (Icc a b) fun z => D.normalizedFrame z.1 j z.2) ∧
    (∀ t (ht : t ∈ Icc a b), Frame (D.metric t) (D.normalizedFrame t) ∧
      (∀ w : Tests X Mat₃, divergence (D.riemannian ht) (D.normalizedConnection ht) w = 0) ∧
      ∀ x, SignType.sign (frameArray fun j => D.normalizedFrame t j x).det =
        SignType.sign (frameArray fun j => e j (a,x)).det) ∧
    ∀ j m x, iteratedFDerivWithin ℝ m (fun z : Event => D.normalizedFrame z.1 j z.2)
      (Icc a b ×ˢ univ) (a,x) = iteratedFDerivWithin ℝ m (e j) (Ico a s ×ˢ univ) (a,x) := by
  have hab := hs.1.trans hs.2
  have h₁ (t : ℝ) (ht : t ∈ Ico a s) (j : Fin 3) (x : X) :
      D.normalizedFrame t j x = e j (t,x) :=
    (congrFun (congrFun (leaf_agreement D hs hm he hF hi hCst hΓ hc hη hA hA₀ ⟨t, ht⟩) j) x).symm
  have hγ (t : ℝ) (ht : t ∈ Icc a b) := (hΓ t ht).trans windowThreshold_le
  refine ⟨h₁, fun j => ?_, fun t ht => ⟨D.normalizedFrame_frame ht (hγ t ht),
    D.normalizedConnection_divergence ht (hγ t ht), fun x => ?_⟩, fun j m x => ?_⟩
  · exact (familySmooth_iff hab).mp ((D.smooth_family le_rfl hΓ).2.2.2.1 j)
  · rw [D.normalizedFrame_sign ht x]
    exact congrArg (fun f : Fin 3 → X => SignType.sign (frameArray f).det)
      (funext fun j => hi j x)
  · have he' : EqOn (fun z : Event => D.normalizedFrame z.1 j z.2) (e j) (Ico a s ×ˢ univ) :=
      fun z hz => h₁ z.1 hz.1 j z.2
    have hz : ((a,x) : Event) ∈ (Ico a s ×ˢ univ : Set Event) :=
      ⟨left_mem_Ico.mpr hs.1, mem_univ x⟩
    rw [iteratedFDerivWithin_congr_set (initial_slab hs x)]
    exact iteratedFDerivWithin_congr he' hz m

end Curvature.Coulomb.Overlap
