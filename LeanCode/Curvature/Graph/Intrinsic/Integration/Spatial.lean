import Curvature.Graph.Intrinsic.Embedding
import Curvature.Graph.Intrinsic.Integration.Algebra
import Curvature.Graph.Labels.Transfer.Selection
import Curvature.DivCurl.Assembly.Norms

/-!
# Pointwise length of the second form

For `st:a15-induced:persistence`, use the untraced second-form
array and both inverse induced metric factors. The constant
is fixed by the uniform compact set of admissible first jets.
-/

open Set Filter IsManifold Manifold TopologicalSpace Module
open scoped ENNReal Manifold ContDiff Topology Curvature.NormalFoliation
noncomputable section

namespace Curvature.Graph.Intrinsic
open Harmonic (X)
open NormalFoliation (Data)
open NormalFoliation.Data (timeField)

local notation "S" => 𝓘(ℝ,X)
local notation "A₄" => 𝓘(ℝ,ℝ × X)
local notation "D₄" => 𝓘(ℝ,Einstein.X)
local notation "b₀" => Initial.basis
local notation "R₁" => 𝓘(ℝ,ℝ)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 3000

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y]
    [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y] [NoncompactSpace Y]
    {r R Λ M : ℝ} {n : ℕ} {L : WaveAtlas.Layout Y r R n}
    {A : Type*} {B : ℕ → ℝ} {P : WaveAtlas.Input L A Λ M B}
    {Z : WaveAtlas.Construction.Plan L Λ M}
    (O : WaveAtlas.Construction.Output Z P) (α : A)
    {J : Opens ℝ} {f : J × Y → Z.params.interval} (h : Clock.Ordered X f)
    (hs : Clock.Spacelike (O.collar α).d f) (s : J)

    (ht : ∀ y, (f (s,y)).val ∈ Strip.times Z)
    (hp : ∀ i, ∀ x ∈ Labels.extended Z.selection i,
      ‖fderiv ℝ (Intrinsic.read f s (Labels.label Z.selection i)) x‖ ≤ FirstJets.slope Z.c.C Z.c.a)
    (H : DivCurl.MaximalVacuum (E := X) (O.collar α).d.metric (graph f s)
      (N h (O.collar α).d s) (O.collar α).d.orientation)

open Labels (label working extended available)
open Strip (metric path)
open Sobolev (axis)
open scoped Matrix.Norms.Frobenius


def jetCap (Z : WaveAtlas.Construction.Plan L Λ M) :=
  (FirstJets.uniform_bounds Z.c.C_ge Z.c.a).choose

omit [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y] [NoncompactSpace Y] in
theorem jetCap_pos (Z : WaveAtlas.Construction.Plan L Λ M) :
    0 < jetCap Z := zero_lt_one.trans_le (FirstJets.uniform_bounds Z.c.C_ge Z.c.a).choose_spec.1

def spatialFactor (Z : WaveAtlas.Construction.Plan L Λ M) :=
  (Fintype.card (Fin 3 × Fin 3) : ℝ) * (jetCap Z)^2

omit [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y] [NoncompactSpace Y] in
theorem spatial_contraction {g : BilinearField S Y} (hg : IsRiemannian S g)
    (k : BilinearField S Y) (y : Y) (b : Basis (Fin 3) ℝ (TangentSpace S y))
    (u : FormArray) {C : ℝ} (hc : 0 ≤ C)
    (hh : ∀ i j, |Initial.inverseGram hg b i j| ≤ C)
    (hk : ∀ i j, k y (b i) (b j) = u (i,j)) :
    Initial.normSq hg k y ≤ (Fintype.card (Fin 3 × Fin 3) : ℝ) * C ^ 2 * ‖u‖^2 := by
  let G := Initial.inverseGram hg b
  let K := k y
  let A (i j : Fin 3 × Fin 3) := G i.1 j.1 * G i.2 j.2
  have hA (i j) : |A i j| ≤ C ^ 2 := by
    unfold A
    rw [abs_mul,sq]
    exact mul_le_mul (hh _ _) (hh _ _) (abs_nonneg _) hc
  have hb := array_bound u A (sq_nonneg _) hA
  simp only [Fintype.sum_prod_type] at hb
  refine le_trans ?_ hb
  rw [Initial.normSq_components hg k b]
  refine le_of_eq (Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_)
  change G l a * G k c * K (b l) (b k) * K (b a) (b c) = u (l,k)*u (a,c)*(G l a * G k c)
  unfold K
  rw [hk,hk]
  ring

include ht hp in
theorem spatial_inverse (i : Strip.Index Z) (y : Y) (hy : y ∈ available Z.selection i)
    (l k : Fin 3) :
    |Initial.inverseGram H.spatial (labelBasis (Labels.label_atlas Z.selection i) hy.1) l k| ≤
      jetCap Z := by
  have hx := Labels.working_sub Z.selection i hy.2
  have hw := hp i (label Z.selection i y) hx
  rw [label_inverse,gram_eq O α i h s hy.1 (ht y) hx,
    FirstJets.induced_eq O α i (Strip.time_flow Z (ht y))]
  exact (Einstein.matrix_entry_le _ _ _).trans
    (((FirstJets.uniform_bounds Z.c.C_ge Z.c.a).choose_spec.2 _
      (FirstJets.entry_mem O α i (ht y) hx hw)).2.2.2.2.1)

include hs ht hp in
theorem spatial_entry (i : Strip.Index Z) (y : Y) (hy : y ∈ available Z.selection i)
    (l k : Fin 3) :
    let b := labelBasis (Labels.label_atlas Z.selection i) hy.1
    let c := label Z.selection i
    H.k y (b l) (b k) = second O α i (Intrinsic.read f s c) (c y) (l,k) := by
  dsimp only
  have hx := Labels.working_sub Z.selection i hy.2
  have hw := hp i (label Z.selection i y) hx
  have hi := FirstJets.induced_pos O α i (ht y) hx hw
  have heq : H.k = (spacelike h (O.collar α).d hs s).k := rfl
  rw [heq,labelBasis_apply,labelBasis_apply,second,read_apply s hy.1]
  exact second_in_wave h (O.collar α).d hs s (Labels.label_atlas Z.selection i) hy.1
    Z.params.origin (FirstJets.pullback O α i) (FirstJets.mem_domain i (ht y) hx)
    (FirstJets.time_negative O α i (ht y) hx) hi l k

include hs ht hp in
theorem kLength_bound (i : Strip.Index Z) (y : Y) (hy : y ∈ available Z.selection i) :
    let c := label Z.selection i
    H.kLength y ^ 2 ≤ spatialFactor Z * ‖second O α i (Intrinsic.read f s c) (c y)‖^2 := by
  dsimp only
  change Initial.normSq H.spatial H.k y ≤ _
  exact spatial_contraction H.spatial H.k y _ _ (jetCap_pos Z).le
    (spatial_inverse O α h s ht hp H i y hy) (spatial_entry O α h hs s ht hp H i y hy)

end Curvature.Graph.Intrinsic
