import Curvature.Registration.Graph.Differential

/-!
# Smooth graph sections in the open time interior

For `st:registration:graph-identities`, take an ordinary inverse in the
open part of the extended chart. A continuous section agreeing with it
at the centre agrees on a neighbourhood by injectivity. This needs only
manifold smoothness of Y on the physical slab.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped Manifold ContDiff Topology
noncomputable section

namespace Curvature.Registration
open Harmonic (X)
open Temporal (Leaf Model)

local notation "S" => 𝓘(ℝ,X)
local notation "A" => 𝓘(ℝ,Model)
local notation "B" => 𝓘(ℝ,Einstein.X)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {ψ : Model → M} {z : Model}

theorem smooth_section {F : M → Model} (hf : ContMDiff I A ∞ F)
    (hp : I.IsInteriorPoint (ψ z)) (hd : (mfderiv I A F (ψ z)).IsInvertible)
    (hc : ContinuousAt ψ z) (he : F ∘ ψ =ᶠ[𝓝 z] id) : ContMDiffAt A I ∞ ψ z := by
  let p := ψ z
  let c := extChartAt I p
  let Y := F ∘ c.symm
  have hm : c p ∈ interior c.target := I.isInteriorPoint_iff.mp hp
  have ht : c.target ∈ 𝓝 (c p) := mem_interior_iff_mem_nhds.mp hm
  have hy : ContDiffOn ℝ ∞ Y (interior c.target) :=
    (contMDiffOn_iff_contDiffOn.mp
      (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm _))).mono interior_subset
  have hi : Function.Injective (fderiv ℝ Y (c p)) := by
    have h₁ := ((hy.contDiffAt (isOpen_interior.mem_nhds hm)).differentiableAt
      (by simp)).mdifferentiableAt
    have h₂ : MDifferentiableAt I 𝓘(ℝ,E) c p :=
      mdifferentiableAt_extChartAt (mem_chart_source H _)
    have h₃ : Y ∘ c =ᶠ[𝓝 p] F := by
      filter_upwards [extChartAt_source_mem_nhds (I := I) p] with x hx
      exact congrArg F (c.left_inv hx)
    have hD := h₃.mfderiv_eq (I := I) (I' := A)
    rw [mfderiv_comp _ h₁ h₂,mfderiv_eq_fderiv] at hD
    intro x y heq
    have hs := (chartD_invertible I (mem_extChartAt_source p)).surjective
    obtain ⟨u,rfl⟩ := hs x
    obtain ⟨v,rfl⟩ := hs y
    apply congrArg (chartD I p p)
    apply hd.injective
    exact (DFunLike.congr_fun hD u).symm.trans (heq.trans (DFunLike.congr_fun hD v))
  have hdim : finrank ℝ E = finrank ℝ Model := by
    obtain ⟨e,_⟩ := hd
    rw [← tangent_finrank (I := I) p,← tangent_finrank (I := A) (F p)]
    exact e.toLinearEquiv.finrank_eq
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ Y (c p)).toLinearMap) hdim).mp hi
  let L := LinearEquiv.ofBijective (fderiv ℝ Y (c p)).toLinearMap ⟨hi,hs⟩
  obtain ⟨e,heq,hs,_,_,hi'⟩ :=
    smoothLocalInverse_of_linearEquiv isOpen_interior hm hy (by simp) (L := L) rfl
  have hyz : e (c p) = z := by
    rw [heq,show Y (c p) = F p from congrArg F (c.left_inv (mem_extChartAt_source p))]
    exact he.eq_of_nhds
  have hz : z ∈ e.target := hyz ▸ e.map_source hs
  have hcz : e.symm z = c p := by rw [← hyz,e.left_inv hs]
  have hc' : ContMDiffAt 𝓘(ℝ,E) I ∞ c.symm (e.symm z) := by
    rw [hcz]
    exact (contMDiffOn_extChartAt_symm p).contMDiffAt ht
  have hi'' := (hi'.contDiffAt (e.open_target.mem_nhds hz)).contMDiffAt
  apply (hc'.comp z hi'').congr_of_eventuallyEq
  have hcp : ContinuousAt (c ∘ ψ) z := (continuousAt_extChartAt (I := I) p).comp hc
  filter_upwards [he,hc.preimage_mem_nhds (extChartAt_source_mem_nhds (I := I) p),
    hcp.preimage_mem_nhds (e.open_source.mem_nhds hs)] with w hw hw' hw''
  have hy' : e.symm w = c (ψ w) := by
    have h : e (c (ψ w)) = w := by
      rw [heq,show Y (c (ψ w)) = F (ψ w) from congrArg F (c.left_inv hw')]
      exact hw
    exact (congrArg e.symm h).symm.trans (e.left_inv hw'')
  rw [Function.comp_apply,hy',c.left_inv hw']

variable [TopologicalSpace N] [ChartedSpace X N]
    [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N]
    [ConnectedSpace N] [IsManifold S ∞ N]
    {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ} {Y : M → Einstein.X}
    {F : ℝ × N → M} {T : ℝ} {γ : BilinearField S N}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    {G : Einstein.X → Chart.Form Einstein.X} {N₀ : Einstein.X → Einstein.X}
    {U₁ : Set Einstein.X} {η : Model → ℝ} {D : Set Model}

theorem SectionOn.smooth (h : SectionOn t Y ψ η D) (P : Physical I g J t F 0 T γ)
    (hs : P.Smooth) (hY : ContMDiff I B ∞ Y) (h₀ : FutureAxis G N₀ U₁)
    (ho : IsOpen D) (ht : D ⊆ Ioo 0 T ×ˢ univ)
    (hr : ∀ z ∈ D, R1At I g t Y G N₀ U₁ (ψ z)) :
    ContMDiffOn A I ∞ ψ D ∧ ContDiffOn ℝ ∞ η D := by
  have hc (z) (hz : z ∈ D) : ContMDiffAt A I ∞ ψ z := by
    have hp : I.IsInteriorPoint (ψ z) := by
      rw [P.space.slab.interior,h.time z hz,P.interval,interior_Icc]
      exact (ht hz).1
    exact smooth_section (coordinates_smooth hs.1.clock hY) hp
      (P.coordinates_invertible hY h₀ (hr z hz)) (h.continuous.continuousAt (ho.mem_nhds hz))
      ((ho.eventually_mem hz).mono (h.left · ·))
  have hh : ContMDiffOn A I ∞ ψ D := fun z hz => (hc z hz).contMDiffWithinAt
  have hη : ContDiffOn ℝ ∞ (Y ∘ ψ) D :=
    contMDiffOn_iff_contDiffOn.mp (hY.comp_contMDiffOn hh)
  refine ⟨hh,((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 0).contDiff.comp_contDiffOn hη).congr ?_⟩
  intro z hz
  change η z = Y (ψ z) 0
  rw [h.value z hz,Einstein.point_time]

end Curvature.Registration
