import Curvature.Cartan.Remainder.Slices
import Curvature.LowReference.ExportTransfer.Matched
import Curvature.Recovery.Order.Scalar
import Curvature.Recovery.Order.SliceSup

/-!
# Norms on corresponding leaves of two clocks

For `st:fd180-7:cartan`. A framed slab whose leaves are parametrized by `ℝ³` is compared with a
second framed slab. At corresponding times the levels of the second slab have a parametrization by
the same labels with the same induced metric, and the change of the clock preserves Lebesgue
measure. For arrays whose entries agree up to fixed signs at the points with the same label, all the
norms on the leaves, the mixed norms and the weak norms coincide.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.LowReference.ExportTransfer

open Cartan (Potential)
open Cartan.Remainder (weakSlice weakSlice_eq)
open Connection (Level Setting)
open DivCurl (arrayNorm)
open Green (covectorLength)
open Harmonic (X volumeMeasure)
open Recovery
open SliceMeasurable (timeMeasure)

/-! ### Two parametrizations of a level -/

section Level

variable {N N' : Type*} [TopologicalSpace N] [ChartedSpace X N] [IsManifold 𝓘(ℝ,X) ∞ N]
  [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N] [TopologicalSpace N']
  [ChartedSpace X N'] [IsManifold 𝓘(ℝ,X) ∞ N'] [SecondCountableTopology N'] [MeasurableSpace N']
  [BorelSpace N']

/-- The volume measure only depends on the metric. -/
theorem leafVolume_congr {b b' : BilinearField 𝓘(ℝ,X) N} (hb : IsRiemannian 𝓘(ℝ,X) b)
    (hb' : IsRiemannian 𝓘(ℝ,X) b') (h : b = b') : volumeMeasure hb = volumeMeasure hb' := by
  subst h
  rfl

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}

/-- Two parametrizations of a level differ by an isometry. -/
theorem exists_label (C : Setting I g t) {s : ℝ} {j : N → M} {j' : N' → M}
    (L : Level I 𝓘(ℝ,X) t s j) (L' : Level I 𝓘(ℝ,X) t s j') :
    ∃ e : N ≃ₘ^∞⟮𝓘(ℝ,X),𝓘(ℝ,X)⟯ N', (∀ x, j' (e x) = j x) ∧
      inducedField 𝓘(ℝ,X) 𝓘(ℝ,X) e (inducedField 𝓘(ℝ,X) I j' g) = inducedField 𝓘(ℝ,X) I j g ∧
      MeasurePreserving e (volumeMeasure (C.spatial L)) (volumeMeasure (C.spatial L')) := by
  obtain ⟨e,he,hm⟩ := Atoms.exists_isometry (EuclideanSpace.basisFun (Fin 3) ℝ) L.smooth L'.smooth
    L.embedding L'.embedding L.injective L'.injective (L.full.trans L'.full.symm) (C.spatial L)
    (C.spatial L')
  refine ⟨e,congrFun he,?_,hm⟩
  subst he
  funext p
  ext v w
  have hd (v) := mfderiv_comp_apply p (L'.smooth.mdifferentiable (by simp) (e p))
    (e.mdifferentiable (by simp) p) v
  exact congrArg₂ (fun x y => g (j' (e p)) x y) (hd v).symm (hd w).symm

end Level

/-! ### Corresponding leaves -/

variable {E₀ H₀ M₀ E H M : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀]
  [FiniteDimensional ℝ E₀] [TopologicalSpace H₀] [TopologicalSpace M₀] [ChartedSpace H₀ M₀]
  {I₀ : ModelWithCorners ℝ E₀ H₀} [IsManifold I₀ ∞ M₀] {g₀ : BilinearField I₀ M₀} {t₀ : M₀ → ℝ}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  {g : BilinearField I M} {t : M → ℝ} {C₀ : Setting I₀ g₀ t₀} {C : Setting I g t}
  {J₀ J : Time.Interval} {j₀ : J₀ → X → M₀} {P : J → Type*} [∀ s, TopologicalSpace (P s)]
  [∀ s, ChartedSpace X (P s)] [∀ s, IsManifold 𝓘(ℝ,X) ∞ (P s)]
  [∀ s, SecondCountableTopology (P s)] [∀ s, MeasurableSpace (P s)] [∀ s, BorelSpace (P s)]
  {j : ∀ s, P s → M}

/-- The point of the first slab with the time and the label of the second clock. -/
def firstPoint (j₀ : J₀ → X → M₀) (e : J ≃ᵐ J₀) (q : J × X) : M₀ := j₀ (e q.1) q.2

/-- The point of the second slab with the given time and label. -/
def secondPoint (y : J → X → M) (q : J × X) : M := y q.1 q.2

/-- The level of the second slab at the time `τ` has a parametrization `y τ` by the labels with the
metric of the first slab at the time `e τ`, and `e` preserves the Lebesgue measure. -/
structure SameLeaves (h₀ : FramedSlab C₀ J₀ (fun _ => X) j₀) (h : FramedSlab C J P j)
    (e : J ≃ᵐ J₀) (y : J → X → M) : Prop where
  level : ∀ τ, Level I 𝓘(ℝ,X) t τ.val (y τ)
  metric : ∀ τ, inducedField 𝓘(ℝ,X) I₀ (j₀ (e τ)) g₀ = inducedField 𝓘(ℝ,X) I (y τ) g
  time : MeasurePreserving e (timeMeasure J) (timeMeasure J₀)

namespace SameLeaves

variable {h₀ : FramedSlab C₀ J₀ (fun _ => X) j₀} {h : FramedSlab C J P j} {e : J ≃ᵐ J₀}
  {y : J → X → M} (S : SameLeaves h₀ h e y)
include S

omit [∀ s, SecondCountableTopology (P s)] [∀ s, MeasurableSpace (P s)]
  [∀ s, BorelSpace (P s)] in
/-- The volume of the leaves in the labels. -/
theorem volume (τ : J) : volumeMeasure (C.spatial (S.level τ)) = h₀.leaves.measure (e τ) :=
  leafVolume_congr (C.spatial (S.level τ)) (C₀.spatial (h₀.level (e τ))) (S.metric τ).symm

/-- The norms of functions with the same modulus at corresponding points. -/
theorem norm {f₀ : M₀ → ℝ} {f : M → ℝ} (τ : J) (hf : ∀ x, ‖f (y τ x)‖ = ‖f₀ (j₀ (e τ) x)‖)
    (p : ℝ≥0∞) : eLpNorm (fun x => f (j τ x)) p (h.leaves.measure τ) =
      eLpNorm (fun x => f₀ (j₀ (e τ) x)) p (h₀.leaves.measure (e τ)) := by
  refine (level_norm C (h.level τ) (S.level τ) f p).trans ?_
  refine (eLpNorm_congr_norm_ae (.of_forall hf)).trans ?_
  exact congrArg (fun μ : Measure X => eLpNorm (fun x => f₀ (j₀ (e τ) x)) p μ) (S.volume τ)

section Arrays

variable {κ : Type*} [Fintype κ] {ε : κ → ℝ} {U₀ : M₀ → κ → ℝ} {U : M → κ → ℝ}
  (r : Signed (firstPoint j₀ e) (secondPoint y) ε U₀ U)
include r

theorem slice (p : ℝ≥0∞) (τ : J) : h.leaves.slice p U τ = h₀.leaves.slice p U₀ (e τ) :=
  S.norm (f₀ := fun q => arrayNorm (U₀ q)) (f := fun q => arrayNorm (U q)) τ
    (fun x => congrArg Norm.norm (r.length (τ,x))) p

theorem meet (ps : List ℝ≥0∞) (τ : J) : h.leaves.meet U ps τ = h₀.leaves.meet U₀ ps (e τ) :=
  congrArg List.sum (List.map_congr_left fun p _ => S.slice r p τ)

theorem sup (p : ℝ≥0∞) : h.leaves.sup p U = h₀.leaves.sup p U₀ :=
  (iSup_congr (S.slice r p)).trans (e.toEquiv.iSup_comp (g := h₀.leaves.slice p U₀))

/-- The mixed norms agree, including the essential suprema. -/
theorem mixed (q p : ℝ≥0∞) : h.leaves.mixed q p U = h₀.leaves.mixed q p U₀ := by
  have h₁ : h.leaves.mixed q p U = eLpNorm (h₀.leaves.slice p U₀ ∘ e) q (timeMeasure J) :=
    congrArg (fun f : J → ℝ≥0∞ => eLpNorm f q (timeMeasure J)) (funext (S.slice r p))
  rw [h₁,← e.measurableEmbedding.eLpNorm_map_measure,S.time.map_eq]
  rfl

/-- The strict superlevel sets have the same volume. -/
theorem distribution (l : ℝ) (τ : J) :
    h.leaves.measure τ {x : P τ | l < arrayNorm (U (j τ x))} =
      h₀.leaves.measure (e τ) {x : X | l < arrayNorm (U₀ (j₀ (e τ) x))} := by
  obtain ⟨a,ha,-,hm⟩ := exists_label C (h.level τ) (S.level τ)
  have h₁ : {x : P τ | l < arrayNorm (U (j τ x))} =
      a ⁻¹' {x : X | l < arrayNorm (U₀ (j₀ (e τ) x))} := by
    ext x
    have hx : arrayNorm (U (j τ x)) = arrayNorm (U₀ (j₀ (e τ) (a x))) :=
      (congrArg (fun p => arrayNorm (U p)) (ha x).symm).trans (r.length (τ,a x))
    change l < arrayNorm (U (j τ x)) ↔ l < arrayNorm (U₀ (j₀ (e τ) (a x)))
    rw [hx]
  have hm' : MeasurePreserving a.toHomeomorph.toMeasurableEquiv (h.leaves.measure τ)
      (volumeMeasure (C.spatial (S.level τ))) := hm
  rw [h₁,← S.volume τ]
  exact hm'.measure_preimage_equiv _

/-- The weak norms agree. -/
theorem weak (τ : J) : weakSlice h.leaves U τ = weakSlice h₀.leaves U₀ (e τ) := by
  rw [weakSlice_eq,weakSlice_eq]
  refine iSup_congr fun l => iSup_congr fun _ => ?_
  exact congrArg (fun a : ℝ≥0∞ => ENNReal.ofReal l * a ^ (1/3:ℝ)) (S.distribution r l τ)

end Arrays

end SameLeaves

end Curvature.LowReference.ExportTransfer
