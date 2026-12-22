import Curvature.Exterior.Input
import Curvature.Exterior.WaveFormula.Basic

/-!
# A physical phase on the original normal slab

Step 1 of `st:a16-exterior:phase`. The time-space product and the
Cartesian four-vector describe the same closed slab. Converting the
metric through the nine entry coordinates keeps the Frobenius length
in the scaled phase and the original derivative in the second form.
-/

open Set
open scoped ContDiff Manifold Real RealInnerProductSpace Curvature.Optical.Slab
noncomputable section

namespace Curvature.Exterior

open Angular (Sphere Space)
open Einstein (X Mat point spacetime entryMap)
open Einstein.BottomConstraints (domain mem_domain)
open Optical.NormalData (Family Model momentum)
open Optical.Slab (side Smooth)
open Extension.Classical (entries)
open Sobolev (axis)

set_option synthInstance.maxSize 3072

/-- The phase hypotheses at the physical scale, on the given fields. -/
structure PhaseInput (f : Fields) (R₀ : ℝ) (u : Family) : Prop where
  radius : 1 ≤ R₀
  smooth : Optical.Slab.SmoothParam Model (Icc 0 f.S) u
  nonzero : ∀ t ∈ Icc 0 f.S, ∀ x w, momentum u t x w ≠ 0
  equation : ∀ t ∈ Icc 0 f.S, ∀ x w, HasDerivWithinAt (fun v => u (v,x,w))
    (f.lapse t x * √(Star.μ (f.spatial t x)⁻¹ (momentum u t x w))) (Icc 0 f.S) t
  affine : ∀ x : Space, R₀ < ‖x‖ → ∀ w : Sphere, u (0,x,w) = ⟪x,w.val⟫

namespace Input

variable {p : Parameters} {η R R₀ S t : ℝ} {f : Fields} {u : Family}

private theorem product_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : X → F} (hg : ∀ z ∈ domain S univ, Coarea.ExtendsAt ∞ (domain S univ) z g) :
    Smooth (Icc 0 S) (g ∘ spacetime) := by
  have hm : MapsTo spacetime (side (Icc 0 S) Space) (domain S univ) :=
    fun _ hz => mem_domain.mpr hz
  intro z hz
  obtain ⟨G,U,ho,hu,hs,he⟩ := hg _ (hm hz)
  exact Optical.Slab.germ_iff.mpr ⟨spacetime ⁻¹' U, G ∘ spacetime,
    ho.preimage spacetime.continuous,hu,hs.comp spacetime.contDiff.contDiffOn
      (mapsTo_preimage _ _), fun _ h => he ⟨hm h.1,h.2⟩⟩

section Entries
open scoped Matrix.Norms.L2Operator

private theorem entries_smooth (d : Input p η f) :
    Smooth (Icc 0 f.S) (entryMap 3 ∘ f.g ∘ spacetime) := by
  have h := product_smooth d.geometry.spatial
  exact fun z hz => (h z hz).postcomp (a := entryMap 3) hz isOpen_univ
    (mem_univ _) (entryMap 3).contDiff.contDiffOn

private theorem entries_time (d : Input p η f) (ht : t ∈ Icc 0 f.S) (x : Space) :
    HasDerivWithinAt (fun v => entryMap 3 (f.g (point v x)))
      (entryMap 3 (fderivWithin ℝ f.g f.D (point t x) (axis 0))) (Icc 0 f.S) t := by
  have hm : MapsTo (fun v => point v x) (Icc 0 f.S) f.D :=
    fun _ hv => mem_domain.mpr ⟨hv,mem_univ _⟩
  have hl : HasDerivAt (fun v => point v x) (axis 0) t := by
    rw [← Einstein.spacetime_time]
    exact spacetime.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
  have hg := (d.geometry.spatial_smooth.differentiableOn (by simp) _ (hm ht)).hasFDerivWithinAt
  exact (entryMap 3).hasFDerivAt.comp_hasDerivWithinAt t
    (hg.comp_hasDerivWithinAt t hl.hasDerivWithinAt hm)

end Entries

open scoped Matrix.Norms.Frobenius

variable (d : Input p η f)

include d in
theorem product_metric :
    Smooth (Icc 0 f.S) (fun z : ℝ × Space => f.spatial z.1 z.2) := by
  intro z hz
  exact (entries_smooth d z hz).postcomp (a := entries.toLinearMap.toContinuousLinearMap)
    hz isOpen_univ (mem_univ _) entries.toLinearMap.toContinuousLinearMap.contDiff.contDiffOn

/-- All scales share the same lapse, metric and physical phase. -/
def phase (hu : PhaseInput f R₀ u) (hR : 1 ≤ R) : ScaledPhase p.Λ R R₀ f.S where
  ellipticity := p.ellipticity
  scale := hR
  radius := hu.radius
  time := ⟨d.geometry.duration,d.time⟩
  n z := f.lapse z.1 z.2
  g z := f.spatial z.1 z.2
  u := u
  smooth_n := product_smooth d.geometry.lapse
  smooth_g := d.product_metric
  smooth_u := hu.smooth
  lapse := fun _ ht _ => d.lapse _ (mem_domain.mpr ⟨ht,mem_univ _⟩)
  symmetric := fun _ _ _ => Einstein.symm _
  metric := fun _ ht _ => d.bounds _ (mem_domain.mpr ⟨ht,mem_univ _⟩)
  nonzero := hu.nonzero
  equation := hu.equation
  affine := hu.affine

variable (hu : PhaseInput f R₀ u) (hR : 1 ≤ R)

@[simp] theorem phase_spatial (t : ℝ) :
    WaveFormula.spatial (d.phase hu hR) t = f.spatial t := rfl

/-- At both caps use uniqueness of the derivative within the original
interval. No value off the normal slab enters the second form. -/
theorem phase_k (ht : t ∈ Icc 0 f.S) :
    WaveFormula.k (d.phase hu hR) t = f.k t := by
  funext x
  have hd := entries.toLinearMap.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t
    (entries_time d ht x)
  exact congrArg (fun H : Mat 3 => -(2 * f.lapse t x)⁻¹ • H)
    (hd.derivWithin (uniqueDiffOn_Icc d.geometry.duration t ht))

theorem phase_trace (ht : t ∈ Icc 0 f.S) (x : Space) :
    Einstein.ConstraintFields.trace (WaveFormula.spatial (d.phase hu hR) t)
      (WaveFormula.k (d.phase hu hR) t) x = 0 := by
  rw [d.phase_spatial hu hR,d.phase_k hu hR ht]
  exact d.maximal _ ht x

theorem phase_maximal : WaveFormula.Maximal (d.phase hu hR) :=
  fun _ ht => d.phase_trace hu hR (Ioo_subset_Icc_self ht)

end Input
end Curvature.Exterior
