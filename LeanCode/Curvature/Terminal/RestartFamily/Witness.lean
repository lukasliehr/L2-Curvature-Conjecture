import Curvature.Introduction.Development.Cuts.Prefix
import Curvature.Introduction.Propagation.Local.Cut
import Curvature.Restart.Assemble.Size

/-!
# Developments of one datum on half-open or closed intervals

For `st:fd208-1:restart-family`. A witness is a smooth admissible development of the datum on
`[0,e)` or `[0,e]` with its own spacetime. The common bounds of a family only concern the full
leaves before the endpoint. The pointwise bound of the second form is a bound of the supremum of
its length. Both sizes are invariant under an isometry which preserves the second forms, so they
pass to the cut `[0,b]` of a closed development. The cut has the same product in the labels.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 1024

namespace Curvature.Terminal.RestartFamily

open Harmonic (X)
open Propagation (CutDevelopment)
open Restart.GraphSlab (lengthSup lengthSup_eq)
open Temporal (Leaf inclusion)
open Time.Forward (closedPrefix closedPrefix_subset)
open TimeCut (Cut restricted leafCharts leafManifold)

universe u v₁ v₂ w

local notation "S₃" => 𝓘(ℝ,X)

set_option linter.checkUnivs false in
/-- A smooth admissible normalized maximal development of the datum on `[0,e)` or `[0,e]`. The
spacetime is in the universe `w`. -/
structure Witness (D : MaximalData.{u}) (e : ℝ) where
  E : Type v₁
  K : Type v₂
  Y : Type w
  [normed : NormedAddCommGroup E]
  [space : NormedSpace ℝ E]
  [finite : FiniteDimensional ℝ E]
  [model : TopologicalSpace K]
  [top : TopologicalSpace Y]
  [charts : ChartedSpace K Y]
  I : ModelWithCorners ℝ E K
  [smooth : IsManifold I ∞ Y]
  [hausdorff : T2Space Y]
  [countable : SecondCountableTopology Y]
  J : Time.Forward
  carrier : J.carrier = Ico 0 e ∨ J.carrier = Icc 0 e
  t : Y → ℝ
  g : BilinearField I Y
  ι : D.M → Y
  F : ℝ × D.M → Y
  [slices : ∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
  [sliceSmooth : ∀ s : J, IsManifold S₃ ∞ (Leaf J.toDomain t s)]
  dev : Development D I J g t ι F
  clock : dev.Smooth
  admissible : dev.Admissible

namespace Witness
attribute [instance] normed space finite model top charts smooth hausdorff countable slices
  sliceSmooth

variable {D : MaximalData.{u}} {e : ℝ}

/-- The bounds of a member, required on the full leaves before the endpoint only. -/
def Bounded (W : Witness.{u,v₁,v₂,w} D e) (κ : ℝ) (A : ℕ → ℝ) : Prop :=
  ∀ s : W.J, s.val < e → lengthSup (W.dev.datum s) ≤ ENNReal.ofReal κ ∧
    ∀ q, (W.dev.datum s).P q ≤ ENNReal.ofReal (A q)

theorem before (W : Witness.{u,v₁,v₂,w} D e) : Ico 0 e ⊆ W.J.carrier := by
  rcases W.carrier with h|h
  · exact h.ge
  · exact Ico_subset_Icc_self.trans h.ge

/-- A development with its interval is a witness. -/
def of {E : Type v₁} {K : Type v₂} {Y : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace K] [TopologicalSpace Y] [ChartedSpace K Y]
    {I : ModelWithCorners ℝ E K} [IsManifold I ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    {J : Time.Forward} {t : Y → ℝ} {g : BilinearField I Y} {ι : D.M → Y} {F : ℝ × D.M → Y}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S₃ ∞ (Leaf J.toDomain t s)] (d : Development D I J g t ι F)
    (hd : d.Smooth) (ha : d.Admissible) (hJ : J.carrier = Ico 0 e ∨ J.carrier = Icc 0 e) :
    Witness.{u,v₁,v₂,w} D e where
  E := E
  K := K
  Y := Y
  I := I
  J := J
  carrier := hJ
  t := t
  g := g
  ι := ι
  F := F
  dev := d
  clock := hd
  admissible := ha

/-- A closed development is a witness. -/
def ofCut (P : CutDevelopment.{u,w} D e) : Witness.{u,0,0,w} D e :=
  of P.dev P.clock P.admissible (.inr P.carrier)

theorem ofCut_bounded (P : CutDevelopment.{u,w} D e) {κ : ℝ} {A : ℕ → ℝ} :
    (ofCut P).Bounded κ A ↔ ∀ s : P.J, s.val < e →
      lengthSup (P.dev.datum s) ≤ ENNReal.ofReal κ ∧
        ∀ q, (P.dev.datum s).P q ≤ ENNReal.ofReal (A q) := Iff.rfl

end Witness

/-- The supremum of the length of the second form is bounded exactly when the length is bounded at
every point. -/
theorem lengthSup_le_iff {D : MaximalData.{u}} {κ : ℝ} (hκ : 0 ≤ κ) :
    lengthSup D ≤ ENNReal.ofReal κ ↔
      ∀ x, D.metric.tensorNorm (Tensor.ofFormField D.k x) ≤ κ :=
  iSup_le_iff.trans (forall_congr' fun _ => ENNReal.ofReal_le_ofReal_iff hκ)

section Transfer

variable {D D₀ : MaximalData.{u}} {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D₀.M → M} {F : ℝ × D₀.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J.toDomain t s)]

/-- The sizes are invariant under an isometry of leaves which preserves the second forms. -/
theorem sizes_eq (d : Development D₀ I J g t ι F) {c : ℝ} (P : CutDevelopment.{u,w} D c)
    (v : P.J) (r : J) (φ : Leaf P.J.toDomain P.t v ≃ₘ^∞⟮𝓘(ℝ,X),𝓘(ℝ,X)⟯ Leaf J.toDomain t r)
    (h₁ : inducedField 𝓘(ℝ,X) 𝓘(ℝ,X) φ (inducedField 𝓘(ℝ,X) I (inclusion J.toDomain t r) g) =
      inducedField 𝓘(ℝ,X) (𝓡∂ 4) (inclusion P.J.toDomain P.t v) P.g)
    (h₂ : inducedField 𝓘(ℝ,X) 𝓘(ℝ,X) φ (d.space.spacelike r).k = (P.dev.space.spacelike v).k) :
    lengthSup (P.dev.datum v) = lengthSup (d.datum r) ∧
      ∀ m, (P.dev.datum v).P m = (d.datum r).P m :=
  ⟨lengthSup_eq (P.dev.datum v) (d.datum r) φ h₁ h₂,
    IsometricPullback.initial_size (P.dev.datum v) (d.datum r) φ h₁ h₂⟩

end Transfer

/-! ### The cut of a closed development -/

section Cut

variable {D : MaximalData.{u}} {b c : ℝ} (P : CutDevelopment.{u,w} D c) (hb : 0 < b) (hc : b ≤ c)

/-- The restriction of a development on `[0,c]` to `[0,b]`, with the same labels. -/
def cutTo : CutDevelopment.{u,w} D b :=
  let K := closedPrefix (P.time ⟨hb.le,hc⟩) hb
  let hK := closedPrefix_subset (P.time ⟨hb.le,hc⟩) hb
  let C := TimeCut.restrict P.dev.space (K := K.toDomain) hK
  letI := C.charts
  letI := C.manifold
  letI := leafCharts (t := P.t) (K := K.toDomain) (J := P.J.toDomain) hK
  letI := leafManifold (t := P.t) (K := K.toDomain) (J := P.J.toDomain) hK
  { Y := Cut P.t K.toDomain
    J := K
    carrier := rfl
    t := restricted P.t K.toDomain
    g := C.metric P.g
    ι := P.dev.cutInitial K
    F := P.dev.product.restrict (K := K.toDomain) hK
    dev := P.dev.restrict (K := K) hK
    clock := (P.dev.closed_prefix P.clock P.admissible (P.time ⟨hb.le,hc⟩) hb).1
    admissible := (P.dev.closed_prefix P.clock P.admissible (P.time ⟨hb.le,hc⟩) hb).2.1 }

/-- The inclusion identifies each leaf of the cut with the leaf at the same time. -/
theorem cutTo_leaf (v : (cutTo P hb hc).J) : ∃ (r : P.J)
    (φ : Leaf (cutTo P hb hc).J.toDomain (cutTo P hb hc).t v ≃ₘ^∞⟮𝓘(ℝ,X),𝓘(ℝ,X)⟯
      Leaf P.J.toDomain P.t r), r.val = v.val ∧
    inducedField 𝓘(ℝ,X) 𝓘(ℝ,X) φ
        (inducedField 𝓘(ℝ,X) (𝓡∂ 4) (inclusion P.J.toDomain P.t r) P.g) =
      inducedField 𝓘(ℝ,X) (𝓡∂ 4) (inclusion (cutTo P hb hc).J.toDomain (cutTo P hb hc).t v)
        (cutTo P hb hc).g ∧
    inducedField 𝓘(ℝ,X) 𝓘(ℝ,X) φ (P.dev.space.spacelike r).k =
      ((cutTo P hb hc).dev.space.spacelike v).k := by
  let K := closedPrefix (P.time ⟨hb.le,hc⟩) hb
  let hK := closedPrefix_subset (P.time ⟨hb.le,hc⟩) hb
  let C := TimeCut.restrict P.dev.space (K := K.toDomain) hK
  letI := C.charts
  letI := C.manifold
  letI := leafCharts (t := P.t) (K := K.toDomain) (J := P.J.toDomain) hK
  letI := leafManifold (t := P.t) (K := K.toDomain) (J := P.J.toDomain) hK
  let T := C.cutMap P.dev.space P.dev.product hK
  exact ⟨T.index v,T.leaf v,rfl,T.metric v,T.second v⟩

theorem cutTo_sizes (v : (cutTo P hb hc).J) : ∃ r : P.J, r.val = v.val ∧
    lengthSup ((cutTo P hb hc).dev.datum v) = lengthSup (P.dev.datum r) ∧
      ∀ m, ((cutTo P hb hc).dev.datum v).P m = (P.dev.datum r).P m := by
  obtain ⟨r,φ,hr,h₁,h₂⟩ := cutTo_leaf P hb hc v
  exact ⟨r,hr,sizes_eq P.dev (cutTo P hb hc) v r φ h₁ h₂⟩

end Cut

end Curvature.Terminal.RestartFamily
