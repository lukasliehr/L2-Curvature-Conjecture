import Curvature.Cartan.Represented.Coarea.Restriction
import Curvature.Cartan.Represented.Phase

/-!
# A temporal slab on an open phase cut

In st:cartan-wave:represented the cut interior can be empty. Only use
the temporal slab below in the nonempty case. Its slices are indexed
by the original times and inherit the original metric exactly.
-/

open Filter Module Set MeasureTheory IsManifold Manifold TopologicalSpace
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.Cartan
open Harmonic (X)
open Temporal (Leaf inclusion)
open Connection (Setting)

local notation "S" => 𝓘(ℝ,X)
local notation "R" => 𝓘(ℝ,ℝ)

namespace PhaseFamily
open CutCoarea

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} {C : Setting I g t} {J : Time.Domain} {a : J} {b : ℝ}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    {Φ : ℝ × Leaf J t a → M} {h : ReferenceSlab C J a b Φ}
    {Γ : Type*} [MeasurableSpace Γ] [MeasurableSpace M] {ν : Measure Γ} {C₀ : ℝ}
    (P : PhaseFamily h C₀ ν) (γ : Γ) (w : Angular.Sphere)


def region : Opens M := ⟨t ⁻¹' interior (P.cut γ),isOpen_interior.preimage h.slab.clock.continuous⟩

theorem interior_region : (P.region γ : Set M) ⊆ I.interior M :=
  fun p hp => (h.slab.interior p).mpr (interior_mono (P.cut_sub γ) hp)

def timeDomain (hi : (interior (P.cut γ)).Nonempty) : Time.Domain where
  carrier := interior (P.cut γ)
  connected := (convex_iff_ordConnected.mpr (P.cut_ord γ)).interior.ordConnected
  proper := by
    obtain ⟨x,hx⟩ := hi
    obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx)
    refine ⟨x,hx,x+r/2,hB ?_,by linarith⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith

variable (hi : (interior (P.cut γ)).Nonempty)

def index (r : P.timeDomain γ hi) : J := ⟨r.val,P.cut_sub γ (interior_subset r.property)⟩

def leaf (r : P.timeDomain γ hi) (q : Leaf J t (P.index γ hi r)) : P.region γ :=
  ⟨q.val,show t q.val ∈ interior (P.cut γ) by rw [q.property]; exact r.property⟩

theorem leaf_smooth (r : P.timeDomain γ hi) : ContMDiff S I ∞ (P.leaf γ hi r) :=
  (ContMDiff.subtypeVal_comp_iff _ _).mp (h.slab.smooth (P.index γ hi r))

theorem leaf_deriv (r : P.timeDomain γ hi) (q : Leaf J t (P.index γ hi r)) :
    mfderiv S I (P.leaf γ hi r) q = mfderiv S I (inclusion J t (P.index γ hi r)) q := by
  have H := mfderiv_comp q ((contMDiff_subtype_val (I := I)
    (U := P.region γ) (n := ∞)).mdifferentiable (by simp) _)
    ((P.leaf_smooth γ hi r).mdifferentiable (by simp) q)
  rw [inclusion_deriv] at H
  exact H.symm

theorem leaf_metric (r : P.timeDomain γ hi) :
    inducedField S I (P.leaf γ hi r) (metric (P.region γ) g) =
      inducedField S I (inclusion J t (P.index γ hi r)) g := by
  funext x
  ext v w
  rw [inducedField_apply,P.leaf_deriv]
  rfl

theorem clock_grad (p : P.region γ) :
    gradient I (metric (P.region γ) g) (t ∘ Subtype.val) p = gradient I g t p.val := by
  rw [gradient, deriv_restrict _ p (C.clock.mdifferentiable p.val)]
  rfl

theorem clock_sq (p : P.region γ) :
    clockSquare I (metric (P.region γ) g) (t ∘ Subtype.val) p = clockSquare I g t p.val := by
  rw [clockSquare, P.clock_grad]
  rfl

theorem lapse_eq (p : P.region γ) :
    lapse I (metric (P.region γ) g) (t ∘ Subtype.val) p = lapse I g t p.val := by
  rw [lapse,P.clock_sq]
  rfl

theorem normal_eq (p : P.region γ) :
    normal I (metric (P.region γ) g) (t ∘ Subtype.val) p = normal I g t p.val := by
  rw [normal,P.lapse_eq,P.clock_grad]
  rfl

theorem open_slab :
    Coarea.TemporalSlab (V := X) I (metric (P.region γ) g) (P.timeDomain γ hi)
      (t ∘ Subtype.val) (fun r => Leaf J t (P.index γ hi r)) (P.leaf γ hi) where
  dimension := h.slab.dimension
  spatial := h.slab.spatial
  metric := metric_lorentz _ C.atlas C.metric
  clock := h.slab.clock.comp contMDiff_subtype_val
  timelike p := (P.clock_sq γ p).trans_lt (C.timelike p.val)
  values p := p.property
  interior p := by
    have H := I.isInteriorPoint_iff_isInteriorPoint_val.mpr (P.interior_region γ p.property)
    exact iff_of_true H (show t p.val ∈ interior (interior (P.cut γ)) by
      rw [interior_interior]; exact p.property)
  levels r := by
    ext x
    exact ⟨by rintro ⟨q,rfl⟩; exact q.property, fun hx => ⟨⟨x.val,hx⟩,Subtype.ext rfl⟩⟩
  embedding r := Topology.IsEmbedding.of_comp (P.leaf_smooth γ hi r).continuous
    continuous_subtype_val (h.slab.embedding (P.index γ hi r))
  smooth := P.leaf_smooth γ hi
  immersion r x := by rw [P.leaf_deriv]; exact h.slab.immersion _ _

end PhaseFamily
end Curvature.Cartan
