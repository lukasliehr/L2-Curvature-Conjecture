import Curvature.Extension.Classical.Coupled

/-!
# Local control of a smooth correction by whole-space extensions

In the interior argument for `st:classical-extension:annulus-higher`,
a derivative of the correction need only agree near the indicated shell
with a smooth compact representative of a bounded whole-space class.
The extension can be chosen independently at each order and direction.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology

noncomputable section

namespace Curvature.Extension.Classical.Interior

def includeSym0 : Sym0 →L[ℝ] Sym :=
  Sym0.subtypeL.codRestrict Sym (fun x => x.property.1)

def first (v : X → CorrectionValue) (x : X) : Sym := (v x).fst

def second (v : X → CorrectionValue) (x : X) : Sym := includeSym0 (v x).snd

def metricValue (v : X → CorrectionValue) (x : X) : Matrix3 :=
  Radial.euclideanMetric + matrixField (first v) x

def projected (v : X → CorrectionValue) (x : X) : MatArray :=
  entries.symm (project (metricValue v x) (matrixField (second v) x))

def nonlinear (v : X → CorrectionValue) : X → SourceValue :=
  Nloc (matrixField (first v)) (matrixField (second v))

def Represents (z : Correction) (v : X → CorrectionValue) : Prop :=
  z.val.fst.repr =ᵐ[volume] first v ∧ z.val.snd.repr =ᵐ[volume] second v

def Extends (S : Set X) (v : X → CorrectionValue) (B : ℝ) : Prop :=
  ∃ z : Correction, ‖z‖ ≤ B ∧ ∃ w : X → CorrectionValue,
    ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ Represents z w ∧ w =ᶠ[𝓝ˢ S] v

def jet {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ}
    (σ : Fin m → X) (f : X → F) (x : X) := iteratedFDeriv ℝ m f x σ

def UnitDirections {m : ℕ} (σ : Fin m → X) : Prop := ∀ i, ‖σ i‖ ≤ 1

def Controls (H : Set X) (n : ℕ) (v : X → CorrectionValue) (B : ℝ) : Prop :=
  ∀ σ : Fin n → X, UnitDirections σ → Extends H (jet σ v) B

variable {S T : Set X} {v u : X → CorrectionValue} {B C : ℝ}

theorem Extends.mono (h : Extends S v B) (hS : T ⊆ S) (hB : B ≤ C) :
    Extends T v C := by
  obtain ⟨z,hz,w,hw,hk,hr,he⟩ := h
  exact ⟨z,hz.trans hB,w,hw,hk,hr,he.filter_mono (nhdsSet_mono hS)⟩

theorem Extends.congr (h : Extends S v B) (he : v =ᶠ[𝓝ˢ S] u) :
    Extends S u B := by
  obtain ⟨z,hz,w,hw,hk,hr,hwv⟩ := h
  exact ⟨z,hz,w,hw,hk,hr,hwv.trans he⟩

theorem Extends.nonneg (h : Extends S v B) : 0 ≤ B := by
  obtain ⟨z,hz,_⟩ := h
  exact (norm_nonneg z).trans hz

end Curvature.Extension.Classical.Interior
