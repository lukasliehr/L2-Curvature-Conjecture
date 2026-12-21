import Curvature.Green.Comparison.Basic
import Curvature.Introduction.End.Chart

/-!
# Asymptotically Euclidean ends

Definition `st:green:AE-ends` (part03.tex, lines 2682–2694). The
finite family of disjoint charts has the full exterior as target.
The core at every radius strictly beyond the threshold must be
compact. Metric comparison uses the given Riemannian metric on each
whole chart.
-/

open Filter Set Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Green
open Harmonic (X)
open Weighted (exterior)

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M]

/-- Restrict to the source before applying the total chart function. -/
def endTail (χ : OpenPartialHomeomorph M X) (R : ℝ) : Set M :=
  χ.source ∩ χ ⁻¹' (exterior R : Set X)

def endCore {ι : Type*} (χ : ι → OpenPartialHomeomorph M X) (R : ℝ) : Set M :=
  (⋃ i, endTail (χ i) R)ᶜ

theorem endTail_open (χ : OpenPartialHomeomorph M X) (R : ℝ) : IsOpen (endTail χ R) :=
  χ.continuousOn.isOpen_inter_preimage χ.open_source (exterior R).isOpen

theorem endCore_closed {ι : Type*} (χ : ι → OpenPartialHomeomorph M X) (R : ℝ) :
    IsClosed (endCore χ R) :=
  (isOpen_iUnion fun i => endTail_open (χ i) R).isClosed_compl

theorem endCore_mono {ι : Type*} (χ : ι → OpenPartialHomeomorph M X) :
    Monotone (endCore χ) := by
  intro r R hr p hp h
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  exact hp (mem_iUnion.mpr ⟨i,hi.1,hr.trans_lt hi.2⟩)

variable [ChartedSpace X M] {g : BilinearField I M}

/-- The nonempty index set and the constants are parameters. Sources
are open by the chart structure and can vary with the index. -/
structure AEEnds [IsManifold I ∞ M] [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    (hg : IsRiemannian I g) (n : ℕ) (R₀ Λ : ℝ) where
  count : 1 ≤ n
  radius : 0 < R₀
  one : 1 ≤ Λ
  chart : Fin n → OpenPartialHomeomorph M X
  atlas : ∀ i, chart i ∈ maximalAtlas I ∞ M
  target : ∀ i, (chart i).target = (exterior R₀ : Set X)
  disjoint : Pairwise fun i j => Disjoint (chart i).source (chart j).source
  compact : ∀ R, R₀ < R → IsCompact (endCore chart R)
  comparison : ∀ i, Comparison g (chart i) (chart i).source Λ

namespace AEEnds

variable [IsManifold I ∞ M] [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {hg : IsRiemannian I g} {n : ℕ} {R₀ Λ : ℝ} (A : AEEnds hg n R₀ Λ)

def domain (i : Fin n) : Opens M := ⟨(A.chart i).source,(A.chart i).open_source⟩

theorem mem_target (i : Fin n) {x : X} : x ∈ (A.chart i).target ↔ R₀ < ‖x‖ := by
  rw [A.target i]
  rfl

theorem exterior_image (i : Fin n) : (A.chart i) '' (A.chart i).source = (exterior R₀ : Set X) :=
  (A.chart i).image_source_eq_target.trans (A.target i)

theorem bound (i : Fin n) {x : X} (hx : R₀ < ‖x‖) (v : X) :
    Λ⁻¹ * ‖v‖ ^ 2 ≤ Atlas.coefficients (A.chart i) g x v v ∧
    Atlas.coefficients (A.chart i) g x v v ≤ Λ * ‖v‖ ^ 2 :=
  (A.comparison i).bound x ((A.exterior_image i).symm.subset hx) v

theorem tail_image (i : Fin n) {R : ℝ} (hR : R₀ ≤ R) :
    endTail (A.chart i) R = (A.chart i).symm '' (exterior R : Set X) := by
  let χ := A.chart i
  ext p
  constructor
  · intro hp
    exact ⟨χ p,hp.2,χ.left_inv hp.1⟩
  rintro ⟨x,hx,rfl⟩
  have ht := (A.mem_target i).mpr (hR.trans_lt hx)
  exact ⟨χ.map_target ht,show χ (χ.symm x) ∈ (exterior R : Set X) by rwa [χ.right_inv ht]⟩

theorem tail_antitone (i : Fin n) : Antitone (endTail (A.chart i)) :=
  fun _ _ h _ hp => ⟨hp.1,h.trans_lt hp.2⟩

theorem core_on_end (i : Fin n) (R : ℝ) {p : M} (hp : p ∈ (A.chart i).source) :
    p ∈ endCore A.chart R ↔ ‖A.chart i p‖ ≤ R := by
  constructor
  · intro h
    exact le_of_not_gt fun h' => h (mem_iUnion.mpr ⟨i,hp,h'⟩)
  intro h hm
  obtain ⟨j,hj⟩ := mem_iUnion.mp hm
  have he : i = j := by_contra fun hn => Set.disjoint_left.mp (A.disjoint hn) hp hj.1
  subst j
  exact h.not_gt hj.2

private theorem target_mem (i : Fin n) (x : exterior R₀) : x.val ∈ (A.chart i).target :=
  (A.mem_target i).mpr x.property

def diffeo (i : Fin n) : A.domain i ≃ₘ^∞⟮I,I⟯ (exterior R₀) where
  toEquiv := {
    toFun p := ⟨A.chart i p.val,(A.mem_target i).mp ((A.chart i).map_source p.property)⟩
    invFun x := ⟨(A.chart i).symm x.val,(A.chart i).map_target (A.target_mem i x)⟩
    left_inv p := Subtype.ext ((A.chart i).left_inv p.property)
    right_inv x := Subtype.ext ((A.chart i).right_inv (A.target_mem i x)) }
  contMDiff_toFun := by
    refine (ContMDiff.subtypeVal_comp_iff (exterior R₀) _).mp ?_
    exact (contMDiffOn_of_mem_maximalAtlas (A.atlas i)).comp_contMDiff contMDiff_subtype_val
      (fun p => p.property)
  contMDiff_invFun := by
    refine (ContMDiff.subtypeVal_comp_iff (A.domain i) _).mp ?_
    exact (contMDiffOn_symm_of_mem_maximalAtlas (A.atlas i)).comp_contMDiff
      contMDiff_subtype_val (A.target_mem i)

theorem diffeo_apply (i : Fin n) (p : A.domain i) : (A.diffeo i p).val = A.chart i p.val := rfl
theorem diffeo_symm_apply (i : Fin n) (x : exterior R₀) :
    ((A.diffeo i).symm x).val = (A.chart i).symm x.val := rfl

end AEEnds
end Curvature.Green
