import Curvature.Registration.Graph

/-!
# Strict increase of registered heights

For `sc:registration:crossing-cap`, apply the positive time derivative
identity in the open part of the graph. Every vertical segment stays in
the graph because the prescribed radius increases. The top endpoint
requires only continuity.
-/

open Filter Metric Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration
open Harmonic (X)
open Temporal (Leaf Model)

local notation "S" => 𝓘(ℝ,X)
local notation "B" => 𝓘(ℝ,Einstein.X)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N]
    [ConnectedSpace N] [IsManifold S ∞ N]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {J : Time.Domain} {t : M → ℝ} {F : ℝ × N → M} {γ : BilinearField S N}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    {Y : M → Einstein.X} {G : Einstein.X → Chart.Form Einstein.X} {N₀ : Einstein.X → Einstein.X}
    {U₁ : Set Einstein.X} {ψ ψ' : Model → M} {η η' : Model → ℝ}
    {W : Set M} {R₀ Cb b T : ℝ}

namespace Graph

variable (h : Graph I g t Y G N₀ U₁ b T (radius R₀ Cb T) ψ η)
    (P : Physical I g J t F 0 T γ) (hs : P.Smooth)
    (hY : ContMDiff I B ∞ Y) (h₀ : FutureAxis G N₀ U₁) (hR : Radius R₀ Cb b T)
include h P hs hY h₀ hR

theorem height_pos {z : Model} (hz : z ∈ graphDomain b T (radius R₀ Cb T)) (hzt : z.1 < T) :
    HasDerivAt (fun r => η (r,z.2)) (fderiv ℝ η z (1,0)) z.1 ∧
    0 < fderiv ℝ η z (1,0) := by
  let D := {w : Model | w.1 ∈ Ioo b T ∧ ‖w.2‖ < radius R₀ Cb T w.1}
  have ho : IsOpen D := (isOpen_Ioo.preimage continuous_fst).inter
    (isOpen_lt continuous_snd.norm (hR.continuous.comp continuous_fst))
  have hz' : z ∈ D := ⟨⟨hz.1.1,hzt⟩,hz.2⟩
  have ht : D ⊆ Ioo 0 T ×ˢ univ := fun _ hw =>
    ⟨⟨hR.lower.1.trans_lt hw.1.1,hw.1.2⟩,trivial⟩
  have hi : D ⊆ graphDomain b T (radius R₀ Cb T) := fun _ hw =>
    ⟨Ioo_subset_Ioc_self hw.1,hw.2⟩
  have hD : SectionOn t Y ψ η D :=
    ⟨h.continuous.mono hi,h.height_continuous.mono hi,
      fun _ hw => h.time _ (hi hw),fun _ hw => h.value _ (hi hw)⟩
  obtain ⟨U,hu,hm⟩ := h.registration
  obtain ⟨_,_,hη,_,_,hp⟩ := P.graph_identities hs hY h₀ ho ht hu (hm.mono_left hi) hD
  have hd := (hη.contDiffAt (ho.mem_nhds hz')).differentiableAt (by simp)
  exact ⟨hd.hasFDerivAt.comp_hasDerivAt z.1 ((hasDerivAt_id' z.1).prodMk
    (hasDerivAt_const z.1 z.2)),(hp z hz').2.1⟩

theorem vertical_lt {u v : ℝ} {x : X} (hu : (u,x) ∈ graphDomain b T (radius R₀ Cb T))
    (hv : (v,x) ∈ graphDomain b T (radius R₀ Cb T)) (huv : u < v) :
    η (u,x) < η (v,x) := by
  have hm : MapsTo (fun r => (r,x)) (Icc u v) (graphDomain b T (radius R₀ Cb T)) :=
    fun r hr => ⟨⟨hu.1.1.trans_le hr.1,hr.2.trans hv.1.2⟩,
      hu.2.trans_le (hR.increasing.monotone hr.1)⟩
  have hc : ContinuousOn (fun r => η (r,x)) (Icc u v) :=
    h.height_continuous.comp (continuous_id.prodMk continuous_const).continuousOn hm
  have hs' : StrictMonoOn (fun r => η (r,x)) (Icc u v) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc u v) hc ?_
    rw [interior_Icc]
    intro r hr
    obtain ⟨hd,hp⟩ := h.height_pos P hs hY h₀ hR (hm (Ioo_subset_Icc_self hr))
      (hr.2.trans_le hv.1.2)
    exact hd.deriv.symm ▸ hp
  exact hs' (left_mem_Icc.mpr huv.le) (right_mem_Icc.mpr huv.le) huv

theorem target_injective :
    InjOn (fun z : Model => Einstein.point (η z) z.2) (graphDomain b T (radius R₀ Cb T)) := by
  rintro ⟨u,x⟩ hu ⟨v,y⟩ hv he
  have hxy : x = y := by simpa using congrArg Einstein.spacePart he
  subst y
  have hh : η (u,x) = η (v,x) := congrArg (fun w : Einstein.X => w 0) he
  rcases lt_trichotomy u v with hlt|rfl|hlt
  · exact False.elim ((h.vertical_lt P hs hY h₀ hR hu hv hlt).ne hh)
  · rfl
  · exact False.elim ((h.vertical_lt P hs hY h₀ hR hv hu hlt).ne hh.symm)

end Graph
end Curvature.Registration
