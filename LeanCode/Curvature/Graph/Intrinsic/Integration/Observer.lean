import Curvature.Graph.Intrinsic.Integration.Spatial
import Curvature.Graph.Intrinsic.Bounds.Metric
import Curvature.DivCurl.AmbientJets

/-!
# Pointwise observer lengths along the graph

For `st:a15-induced:persistence`, the ambient frame is the
inverse image of the four Cartesian axes under the wave
differential. Every slot, including each derivative slot, is
evaluated in this frame.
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

open Sobolev (axis)

def boundedObserver (g : Chart.Form Einstein.X) (u : Einstein.X) (K : ℝ) :=
  ∀ A : RicciCoordinates.Mat 4, (∀ i j,
    A i j = g (axis i) (axis j) + 2 * g (axis i) u * g (axis j) u) →
    ∀ i j, |A⁻¹ i j| ≤ K

section General

open Sobolev (axis)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y] [IsManifold S ∞ Y]
    {I J : Opens ℝ} {f : J × Y → I} (h : Clock.Ordered X f)
    (d : Data (E := X) I Y) (hs : Clock.Spacelike d f) (s : J)
    {c : OpenPartialHomeomorph Y X} {y : Y} (hc : c ∈ maximalAtlas S ∞ Y)
    (hy : y ∈ c.source)
    {G : MetricField} {Z₀ : WaveMap} {V : Set Param} {O₀ : Set Einstein.X}

open NormalFoliation (box box_atlas)
open Atlas

include hc hy hs in
theorem observer_frame (a : I)
    (P₀ : Chart.MetricPullbackOn Z₀ (coefficients (box a c) d.metric) G V V O₀)
    (hz : ((f (s,y)).val,c y) ∈ V)
    (ht : G (Z₀ ((f (s,y)).val,c y)) (timeVector Z₀ ((f (s,y)).val,c y))
      (timeVector Z₀ ((f (s,y)).val,c y)) < 0)
    (hp : (induced G Z₀ ((f (s,y)).val,c y) (fderiv ℝ (read f s c) (c y))).PosDef)
    (K : ℝ)
    (limit : boundedObserver (G (Z₀ ((f (s,y)).val,c y)))
      (Graph.normal G Z₀ ((f (s,y)).val,c y) (fderiv ℝ (read f s c) (c y))) K) :
    let z := ((f (s,y)).val,c y)
    ∃ b : Basis (Fin 4) ℝ (TangentSpace A₄ (graph f s y)),
      (∀ j, ∀ l : Fin (4+j) → Fin 4,
        d.smooth.jet j (graph f s y) (fun k => b (l k)) =
        Chart.curvatureJet G j (Z₀ z) (axis ∘ l)) ∧
      let A := LinearMap.BilinForm.toMatrix b
        (Observer.form (d.metric (graph f s y)).toBilinForm (N h d s y))
      ∀ i j, |A⁻¹ i j| ≤ K := by
  intro z
  let u := Graph.normal G Z₀ z (fderiv ℝ (read f s c) (c y))
  let g := G (Z₀ z)
  let e := differential (box_atlas a hc) (source (f := f) s hy a)
  obtain ⟨L,hL⟩ := P₀.invertible hz
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map (e.trans L).symm.toLinearEquiv
  have hB (l : Fin 4) : fderiv ℝ Z₀ z (e (b l)) = axis l := by
    change fderiv ℝ Z₀ ((f (s,y)).val,c y) _ = _
    rw [← hL]
    change (e.trans L) (b l) = _
    simp [b,axis]
  refine ⟨b,fun j l => ?_,limit _ (fun i j => ?_)⟩
  · have hh := wave_jet d s hc hy a P₀ hz j (fun k => b (l k))
    exact hh.trans (congrArg (Chart.curvatureJet G j (Z₀ z)) (funext fun k => hB (l k)))
  · rw [LinearMap.BilinForm.toMatrix_apply,Observer.form_apply]
    have he (v w : TangentSpace A₄ (graph f s y)) : d.metric (graph f s y) v w =
        g (fderiv ℝ Z₀ z (e v)) (fderiv ℝ Z₀ z (e w)) :=
      (product_metric d s hc hy a v w).trans (P₀.metric _ hz _ _)
    let T := N h d s y
    change d.metric _ (b i) (b j) + 2 * d.metric _ (b i) T * d.metric _ (b j) T = _
    have ht' : fderiv ℝ Z₀ z (e T) = u := wave_normal h d hs s hc hy a P₀ hz ht hp
    rw [he,he,he,hB,hB,ht']

end General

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


def inverseCap (Z : WaveAtlas.Construction.Plan L Λ M) :=
  metricCap (Z.c.C / 2) + 2 * (jetCap Z)^2

def ambientFactor (Z : WaveAtlas.Construction.Plan L Λ M) (j : ℕ) :=
  (Fintype.card (Fin (4+j) → Fin 4) : ℝ) * (inverseCap Z)^(4+j)

omit [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y] [NoncompactSpace Y] in
theorem inverseCap_nonneg (Z : WaveAtlas.Construction.Plan L Λ M) :
    0 ≤ inverseCap Z := add_nonneg (metricCap_nonneg _) (by positivity)

omit [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y] [NoncompactSpace Y] in
theorem observer_array {j : ℕ} (u : EuclideanSpace ℝ (Fin (4+j) → Fin 4))
    {G : RicciCoordinates.Mat 4} (hG : ∀ i k, |G i k| ≤ inverseCap Z) :
    (∑ a, ∑ b, u a * u b * ∏ l, G (a l) (b l)) ≤ ambientFactor Z j * ‖u‖^2 := by
  refine array_bound u (fun a b => ∏ l, G (a l) (b l))
    (pow_nonneg (inverseCap_nonneg Z) _) ?_
  intro a b
  rw [Finset.abs_prod]
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    Finset.prod_le_prod (s := Finset.univ) (f := fun l => |G (a l) (b l)|)
      (g := fun _ => inverseCap Z) (fun _ _ => abs_nonneg _) (fun _ _ => hG _ _)

theorem matrix_bound (i : Strip.Index Z) {t : ℝ} {x : X} {p : Slope}
    (ht : t ∈ Strip.times Z) (hx : x ∈ extended Z.selection i)
    (hp : ‖p‖ ≤ FirstJets.slope Z.c.C Z.c.a) :
    boundedObserver (metric O α i (path O α i (t,x)))
      (Graph.normal (metric O α i) (path O α i) (t,x) p) (inverseCap Z) := by
  intro A hA
  have P₀ := FirstJets.pullback O α i
  have hz := FirstJets.mem_domain i ht hx
  have hu := Graph.normal_unit P₀.target (P₀.mapsTo hz)
    (FirstJets.time_negative O α i ht hx) (FirstJets.induced_pos O α i ht hx hp)
  have hm : ‖(metric O α i (path O α i (t,x))).inverse‖ ≤ metricCap (Z.c.C / 2) := by
    have Hm := FirstJets.matrix_mem O α i (Strip.time_flow Z ht) x
    rw [show Z.c.C = 2 * (Z.c.C / 2) by ring] at Hm
    exact (form_bounds Hm).2
  have hnu : ‖Graph.normal (metric O α i) (path O α i) (t,x) p‖ ≤ jetCap Z := by
    rw [FirstJets.normal_eq O α i (Strip.time_flow Z ht)]
    exact ((FirstJets.uniform_bounds Z.c.C_ge Z.c.a).choose_spec.2 _
      (FirstJets.entry_mem O α i ht hx hp)).2.2.2.2.2
  exact observer_bound (P₀.target.invertible _ (P₀.mapsTo hz))
    (P₀.target.symm _ (P₀.mapsTo hz)) hu hA hm hnu

theorem contracted_observer (j : ℕ) (y : Y) (b : Basis (Fin 4) ℝ
      (TangentSpace A₄ (graph f s y)))
    (u : EuclideanSpace ℝ (Fin (4+j) → Fin 4))
    (hslot : ∀ l : Fin (4+j) → Fin 4,
      (O.collar α).d.smooth.jet j (graph f s y) (fun k => b (l k)) = u l)
    (hG : let A := LinearMap.BilinForm.toMatrix b
            (Observer.form ((O.collar α).d.metric (graph f s y)).toBilinForm
              (N h (O.collar α).d s y))
          ∀ i k, |A⁻¹ i k| ≤ inverseCap Z) :
    H.WLength j y ^ 2 ≤ ambientFactor Z j * ‖u‖^2 := by
  let A := LinearMap.BilinForm.toMatrix b
    (Observer.form ((O.collar α).d.metric (graph f s y)).toBilinForm (N h (O.collar α).d s y))
  obtain ⟨b₀',hb₀⟩ := H.ambient.frame (graph f s y)
  rw [H.WLength_eq j y b,Real.sq_sqrt (H.ambient.observerSq_nonneg j (H.unit y) hb₀ b)]
  change (∑ l : Fin (4+j) → Fin 4, ∑ k : Fin (4+j) → Fin 4,
    (O.collar α).d.smooth.jet j (graph f s y) (fun a => b (l a)) *
    (O.collar α).d.smooth.jet j (graph f s y) (fun a => b (k a)) * ∏ m, A⁻¹ (l m) (k m)) ≤ _
  simp_rw [hslot]
  exact observer_array (Z := Z) u hG



include hs ht hp in
theorem WLength_bound (i : Strip.Index Z) (j : ℕ) (y : Y) (hy : y ∈ available Z.selection i) :
    let c := label Z.selection i
    H.WLength j y ^ 2 ≤ ambientFactor Z j * ‖ambient O α i (Intrinsic.read f s c) j (c y)‖^2 := by
  dsimp only
  have hx := Labels.working_sub Z.selection i hy.2
  have hw := hp i (label Z.selection i y) hx
  have hi := FirstJets.induced_pos O α i (ht y) hx hw
  obtain ⟨b,hb,hA⟩ := observer_frame h (O.collar α).d hs s
    (Labels.label_atlas Z.selection i) hy.1 Z.params.origin (FirstJets.pullback O α i)
    (FirstJets.mem_domain i (ht y) hx) (FirstJets.time_negative O α i (ht y) hx) hi
      (inverseCap Z) (matrix_bound O α i (ht y) hx hw)
  apply contracted_observer O α h s H j y b
  · intro l
    rw [ambient_apply,read_apply s hy.1]
    exact hb j l
  · exact hA

end Curvature.Graph.Intrinsic
