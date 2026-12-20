import Curvature.Extension.Classical.Entries
import Curvature.Extension.Classical.Notation

/-!
# The coupled residual and its domain

Definition 42.2(3)–(6), `st:classical-extension:coupled`. These total
representatives are interpreted as weak differential expressions only
on the declared domain. The local smooth formula uses ordinary Cartesian
derivatives and does not require decay away from its open domain.
-/

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace Curvature.Extension.Classical

open Weighted Mixed

def metricField (z : Correction) (b : P) (x : X) : Sym :=
  eSym + b.fst.representative x + z.val.fst.representative x

def metric (z : Correction) (b : P) := matrixField (metricField z b)

/-- Algebraic projection removing the metric trace. -/
def project (g W : Matrix3) : Matrix3 :=
  W - ((1 / 3 : ℝ) * (∑ i, ∑ j, g⁻¹ i j * W i j)) • g

def joinedK (z : Correction) (b : P) (x : X) : Matrix3 :=
  project (metric z b x) (matrixField b.snd.repr x + matrixField z.val.snd.repr x)

def weakD (i : Spatial) (f : X → ℝ) := derivative ⊤ (unitIndex i) f

def PhiRaw (z : Correction) (b : P) (x : X) : SourceValue :=
  WithLp.toLp 2
    (scalarCurvature weakD (metric z b) x - normKsq (metric z b) (joinedK z b) x,
      divergence weakD (metric z b) (joinedK z b) x)

def FRaw (z : Correction) (b : P) : X → SourceValue := L0Raw z - PhiRaw z b

def NRaw (z : Correction) := FRaw z 0

def HasPartial (i : Spatial) (f : X → ℝ) : Prop :=
  Sobolev.HasWeakPartial ⊤ (unitIndex i) f (weakD i f)

theorem hasPartial_iff (i : Spatial) (f : X → ℝ) :
    HasPartial i f ↔ ∃ g, Sobolev.HasWeakPartial ⊤ (unitIndex i) f g :=
  ⟨fun h => ⟨_, h⟩, fun ⟨_, h⟩ => derivative_spec h⟩

/-- Only the differentiated Christoffel entries required by the two
Cartesian contractions occur in the derivative assumptions. -/
structure WeakConstraintData (z : Correction) (b : P) : Prop where
  positive : Positive (metric z b) univ
  metric_partial : ∀ i j k, HasPartial i (fun x => metric z b x j k)
  connection_first : ∀ i j l, HasPartial i (christoffel weakD (metric z b) i j l)
  connection_second : ∀ i j l, HasPartial j (christoffel weakD (metric z b) i i l)
  second_partial : ∀ i l j, HasPartial i (fun x => joinedK z b x l j)

def RepresentsY (y : Y) (f : X → SourceValue) : Prop :=
  y.fst.repr =ᵐ[volume] (fun x => (f x).fst) ∧ y.snd.repr =ᵐ[volume] (fun x => (f x).snd)

theorem RepresentsY.unique {y y' : Y} {f : X → SourceValue}
    (hy : RepresentsY y f) (hy' : RepresentsY y' f) : y = y' := by
  have h₁ := hy.1.trans hy'.1.symm
  have h₂ := hy.2.trans hy'.2.symm
  rw [← vol_top] at h₁ h₂
  exact (WithLp.equiv 2 (Z ℝ × Z X)).injective (Prod.ext (Space.ext h₁) (Space.ext h₂))

def PhiDomain (z : Correction) (b : P) : Prop :=
  WeakConstraintData z b ∧ ∃ y : Y, RepresentsY y (PhiRaw z b)

theorem representsY_iff (f : X → SourceValue) :
    (∃ y : Y, RepresentsY y f) ↔
      Mem ⊤ 0 (-5/2) (fun x => (f x).fst) ∧ Mem ⊤ 0 (-5/2) (fun x => (f x).snd) := by
  rw [mem_iff_exists (orderedLayout 0), mem_iff_exists (orderedLayout 0)]
  constructor
  · rintro ⟨y, h₁, h₂⟩
    rw [← vol_top] at h₁ h₂
    exact ⟨⟨y.fst, h₁⟩, ⟨y.snd, h₂⟩⟩
  · rintro ⟨⟨u, h₁⟩, v, h₂⟩
    refine ⟨WithLp.toLp 2 (u, v), ?_, ?_⟩
    · rw [← vol_top]
      exact h₁
    · rw [← vol_top]
      exact h₂

/-- The unique value of the constraint map on its actual domain. -/
def phiValue {z : Correction} {b : P} (h : PhiDomain z b) : Y := h.2.choose

theorem phiValue_spec {z : Correction} {b : P} (h : PhiDomain z b) :
    RepresentsY (phiValue h) (PhiRaw z b) := h.2.choose_spec

def localLinear (V U : X → Matrix3) (x : X) : SourceValue :=
  WithLp.toLp 2
    (∑ i, ∑ j, (Radial.partial₂ i j (fun y => V y i j) x -
      Radial.partial₂ i i (fun y => V y j j) x),
      WithLp.toLp 2 (fun j => ∑ i, Radial.partial₁ i (fun y => U y i j) x))

def Nloc (V U : X → Matrix3) (x : X) : SourceValue :=
  let g := fun y => Radial.euclideanMetric + V y
  let k := fun y => project (g y) (U y)
  localLinear V U x - WithLp.toLp 2
    (scalarCurvature Radial.partial₁ g x - normKsq g k x, divergence Radial.partial₁ g k x)

def Data.joinedMetric (d : Data) (c : Choices) (z : Correction) :=
  metricField z (d.seedClass c)

def Data.joinedSecond (d : Data) (c : Choices) (z : Correction) :=
  joinedK z (d.seedClass c)

theorem Data.joinedMetric_eq (d : Data) (c : Choices) (z : Correction) (x : X) :
    d.joinedMetric c z x = d.gFree c x + z.val.fst.representative x := by
  rw [joinedMetric, metricField, d.seedClass_fst, gFree]

theorem Data.joinedSecond_eq (d : Data) (c : Choices) (z : Correction) :
    d.joinedSecond c z =ᵐ[volume] fun x =>
      project (matrixField (d.joinedMetric c z) x)
        (matrixField (d.kFree c) x + matrixField z.val.snd.repr x) := by
  filter_upwards [d.seedClass_snd_ae c] with x hx
  simp only [joinedSecond, joinedK, matrixField, hx]
  rfl

end Curvature.Extension.Classical
