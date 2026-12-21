import Curvature.Graph.WeakCoordinates.Density
import Curvature.Weighted.Elliptic.SourceSpace.Graph

/-!
# Weighted chart arrays for the graph equation

In `st:fd030-3:spaces`, the class carries the sum of two norms
on the same restricted Lebesgue space. Realize it as the closed
graph of pointwise multiplication from L⁴ to Lᵖ. The requested
space has p = 2. The same construction allows p = 6 for the
coefficient estimates of `st:fd030-3:smooth-map`.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Graph.Spaces
open Weighted.Elliptic (SourceReading)
open scoped Curvature.Weighted.Elliptic

/-- The spatial patch and the chart weight. -/
structure Patch where
  D : Opens X
  w : X → ℝ
  positive : ∀ x ∈ D, 0 < w x
  smooth : ContDiffOn ℝ ∞ w D

namespace Patch

variable (P : Patch) (β : ℝ) (p : ℝ≥0∞) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev μ := volume.restrict (P.D : Set X)

def weighted (q : X → E) (x : X) := P.w x ^ β • q x

def size (q : X → E) := eLpNorm (P.weighted β q) p P.μ + eLpNorm q 4 P.μ

def Mem (q : X → E) := MemLp (P.weighted β q) p P.μ ∧ MemLp q 4 P.μ

variable [Fact (1 ≤ p)]

abbrev Mixed (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ↥((SourceReading.lp E P.μ p).graph (fun x => P.w x ^ β))

abbrev Arrays (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := P.Mixed β 2 E

theorem complete [CompleteSpace E] : CompleteSpace (P.Mixed β p E) := inferInstance

variable {P β p}

theorem agrees (u : P.Mixed β p E) :
    (u.val.fst : X → E) =ᵐ[P.μ] P.weighted β u.val.snd := u.property

def ofMem {q : X → E} (h : P.Mem β p q) : P.Mixed β p E :=
  ⟨WithLp.toLp 1 (h.1.toLp _,h.2.toLp _),h.1.coeFn_toLp.trans
    (h.2.coeFn_toLp.mono fun x hx => congrArg (P.w x ^ β • ·) hx.symm)⟩

theorem ofMem_ae {q : X → E} (h : P.Mem β p q) :
    ((ofMem h).val.snd : X → E) =ᵐ[P.μ] q := h.2.coeFn_toLp

theorem mem_iff {q : X → E} :
    P.Mem β p q ↔ ∃ u : P.Mixed β p E, (u.val.snd : X → E) =ᵐ[P.μ] q := by
  constructor
  · intro h
    exact ⟨ofMem h,ofMem_ae h⟩
  rintro ⟨u,hu⟩
  exact ⟨(Lp.memLp u.val.fst).ae_eq ((agrees u).trans
    (hu.mono fun x hx => congrArg (P.w x ^ β • ·) hx)),(Lp.memLp u.val.snd).ae_eq hu⟩

theorem norm_eq (u : P.Mixed β p E) : ‖u‖ = ‖u.val.fst‖ + ‖u.val.snd‖ :=
  WithLp.prod_norm_eq_of_L1 _

theorem enorm_eq (u : P.Mixed β p E) {q : X → E}
    (h : (u.val.snd : X → E) =ᵐ[P.μ] q) : ‖u‖ₑ = P.size β p q := by
  rw [(SourceReading.lp E P.μ p).norm_eq (fun x => P.w x ^ β) u,
    Lp.enorm_def,Lp.enorm_def,size,eLpNorm_congr_ae h]
  exact congrArg (· + _) (eLpNorm_congr_ae ((agrees u).trans
    (h.mono fun x hx => congrArg (P.w x ^ β • ·) hx)))

theorem enorm_ofMem {q : X → E} (h : P.Mem β p q) : ‖ofMem h‖ₑ = P.size β p q :=
  enorm_eq _ (ofMem_ae h)

theorem ext {u v : P.Mixed β p E} (he : (u.val.snd : X → E) =ᵐ[P.μ] v.val.snd) :
    u = v := (SourceReading.lp E P.μ p).unique _ he

end Patch
end Curvature.Graph.Spaces
