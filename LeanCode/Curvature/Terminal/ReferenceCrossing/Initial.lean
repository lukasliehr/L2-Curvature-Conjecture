import Curvature.Coulomb.TimeRecord.Window.Prefix
import Curvature.Terminal.ReferenceBuffer.LabelArrays

/-!
# Initial sums of two products with a common beginning

For `st:a20-reference-supplier:crossing`, step 3. If the framed product of one slab in normal labels
is a prefix of the framed product of another slab, all derived arrays have the same values in the
labels at the common times, including the one-sided derivatives at time zero. So the leaf measures
at time zero and the eleven norms of `N_init` are the same.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Terminal.ReferenceCrossing

open Bel (ChartPoint)
open Coulomb.TimeRecord (Prefix)
open Harmonic (X)
open LowReference.Selected (initialSum)
open Optical.Lapse (Framed slab)
open Optical.Lapse.Labels (framed)
open ReferenceBuffer (LabelArray curvature_array label_smooth spatial_array temporal_array)
open Strategy (Slab)

local notation "A₄" => 𝓡∂ 4

universe u v

variable {S : Slab.{u}} {F : ℝ × X → S.M} {S' : Slab.{v}} {F' : ℝ × X → S'.M}

/-- The arrays `U` and `U'` have the same values in the labels at the times of the second slab. -/
def SameArray (F : ℝ × X → S.M) (F' : ℝ × X → S'.M) {ι : Type*} (U : ι → S.M → ℝ)
    (U' : ι → S'.M → ℝ) : Prop :=
  ∀ a, ∀ z ∈ slab S'.τ, U' a (F' z) = U a (F z)

section Arrays

variable (P : NormalLapse.Product (V := X) A₄ S.g S.J S.t F)
    (P' : NormalLapse.Product (V := X) A₄ S'.g S'.J S'.t F')
    (p : Prefix (framed P S.setting) (framed P' S'.setting))
include p

/-- The leaf measures at time zero agree. -/
theorem leaf_zero : (framed P' S'.setting).leaf 0 = (framed P S.setting).leaf 0 := by
  have h : (fun x : X => ENNReal.ofReal ((framed P' S'.setting).density (0,x))) =
      fun x => ENNReal.ofReal ((framed P S.setting).density (0,x)) := funext fun x =>
    congrArg ENNReal.ofReal (p.density ⟨left_mem_Icc.mpr S'.positive.le,mem_univ x⟩)
  exact congrArg (fun f : X → ℝ≥0∞ => volume.withDensity f) h

variable {ι : Type*} {U : ι → S.M → ℝ} {U' : ι → S'.M → ℝ}

theorem SameArray.slice [Fintype ι] (h : SameArray F F' U U') (q : ℝ≥0∞) :
    S'.slice q (S'.len U') 0 = S.slice q (S.len U) 0 := by
  have h₁ := Strategy.NormalGraph.framed_slice S' P' q (S'.len U') S'.zero
  have h₂ := Strategy.NormalGraph.framed_slice S P q (S.len U) S.zero
  refine h₁.symm.trans (Eq.trans ?_ h₂)
  have h₃ : (fun x : X => S'.len U' (F' (0,x))) = fun x => S.len U (F (0,x)) := funext fun x =>
    congrArg DivCurl.arrayNorm (funext fun a =>
      h a _ ⟨left_mem_Icc.mpr S'.positive.le,mem_univ x⟩)
  exact congrArg₂ (fun (f : X → ℝ) (m : Measure X) => eLpNorm f q m) h₃ (leaf_zero P P' p)

theorem SameArray.grad (h : SameArray F F' U U') (hU : ∀ a, SmoothScalar A₄ (U a))
    (hU' : ∀ a, SmoothScalar A₄ (U' a)) : SameArray F F' (S.grad U) (S'.grad U') := fun a z hz => by
  have h₁ : LabelArray S F U fun a z => U a (F z) := fun _ _ _ => rfl
  have h₂ : LabelArray S' F' U' fun a z => U' a (F' z) := fun _ _ _ => rfl
  exact ((h₂.grad (P := P') hU' a z hz).symm.trans
    (p.d (label_smooth P hU) (fun i => h i) a hz)).trans (h₁.grad (P := P) hU a z (p.subset hz))

theorem SameArray.time (h : SameArray F F' U U') (hU : ∀ a, SmoothScalar A₄ (U a))
    (hU' : ∀ a, SmoothScalar A₄ (U' a)) : SameArray F F' (S.time U) (S'.time U') := fun a z hz => by
  have h₁ : LabelArray S F U fun a z => U a (F z) := fun _ _ _ => rfl
  have h₂ : LabelArray S' F' U' fun a z => U' a (F' z) := fun _ _ _ => rfl
  exact ((h₂.time (P := P') hU' a z hz).symm.trans
    (p.dt (label_smooth P hU) (fun i => h i) a hz)).trans (h₁.time (P := P) hU a z (p.subset hz))

theorem same_curvature : SameArray F F' S.R S'.R := fun a z hz =>
  ((curvature_array (P := P') a z hz).symm.trans (p.R a hz)).trans
    (curvature_array (P := P) a z (p.subset hz))

theorem same_spatial : SameArray F F' S.A S'.A := fun a z hz =>
  ((spatial_array (P := P') a z hz).symm.trans (p.conn _ _ _ hz)).trans
    (spatial_array (P := P) a z (p.subset hz))

theorem same_temporal : SameArray F F' S.A₀ S'.A₀ := fun a z hz =>
  ((temporal_array (P := P') a z hz).symm.trans (p.conn _ _ _ hz)).trans
    (temporal_array (P := P) a z (p.subset hz))

/-- **The initial sums agree.** The second product is a prefix of the first one, and the two
potentials have the same values in the labels at the common times. -/
theorem initialSum_prefix {V : Fin 3 × Strategy.Pair → S.M → ℝ}
    {V' : Fin 3 × Strategy.Pair → S'.M → ℝ}
    (hV : ∀ b, SmoothScalar A₄ (V b)) (hV' : ∀ b, SmoothScalar A₄ (V' b))
    (h : SameArray F F' V V') : initialSum S' V' = initialSum S V := by
  have hA := same_spatial P P' p
  have h₀ := same_temporal P P' p
  have hd := h₀.grad P P' p S.A₀_smooth S'.A₀_smooth
  have hB := h.grad P P' p hV hV'
  unfold initialSum
  rw [(same_curvature P P' p).slice P P' p 2,hA.slice P P' p 2,
    (hA.grad P P' p S.A_smooth S'.A_smooth).slice P P' p 2,
    (hA.time P P' p S.A_smooth S'.A_smooth).slice P P' p 2,h₀.slice P P' p 4,
    hd.slice P P' p 2,hd.slice P P' p 3,
    (hd.grad P P' p (Slab.grad_smooth S.A₀_smooth) (Slab.grad_smooth S'.A₀_smooth)).slice
      P P' p (3/2),hB.slice P P' p 2,
    (hB.grad P P' p (Slab.grad_smooth hV) (Slab.grad_smooth hV')).slice P P' p 2,
    ((h.time P P' p hV hV').grad P P' p (Slab.time_smooth hV) (Slab.time_smooth hV')).slice
      P P' p 2]

end Arrays

end Curvature.Terminal.ReferenceCrossing
