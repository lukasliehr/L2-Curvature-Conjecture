import Curvature.Geometry.TimeCut.Parametrization.Restriction

/-!
# Product chart regularity on a time cut

For `st:finite-P1:cauchy-restriction`, a forward chart extension
expresses the cut coordinates as a smooth function of ambient coordinates.
Locality on parameter boxes gives continuity of every spatial word and
its time derivative up to the included ends.
-/

open Filter Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.TimeCut.Structure
open Harmonic (X)
open Temporal

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M}
    {J K : Time.Domain} {t : M → ℝ} {F : ℝ × N → M}

local notation "R" => (𝓡∂ 4)
local notation "S" => 𝓘(ℝ, X)

variable (C : Structure I t K) (P : Parametrization I g J t F) (hK : K.carrier ⊆ J.carrier)

theorem product_regular (χ : OpenPartialHomeomorph N X) (hχ : χ ∈ maximalAtlas S ∞ N)
    (a : Cut t K) :
    letI := C.charts
    Parameter.OnBoxes (region R K (P.restrict hK) χ a)
      (extChartAt R a ∘ inLabels (P.restrict hK) χ) := by
  letI := C.charts
  let D := region R K (P.restrict hK) χ a
  let Y := inLabels (P.restrict hK) χ
  have he (z) (hz : z ∈ D) : (Y z).val = inLabels F χ z := P.restrict_val hK hz.1.1 _
  have hs : D ⊆ J.carrier ×ˢ χ.target := fun _ hz => ⟨hK hz.1.1,hz.1.2⟩
  apply Parameter.OnBoxes.of_local
  intro z hz
  let p := Y z
  let b := p.val
  obtain ⟨φ,V,hV,hp,hd,hf⟩ := C.forward p a b hz.2 (mem_extChartAt_source b)
  let W := (extChartAt I b).source ∩ extChartAt I b ⁻¹' V
  have hw : W ∈ 𝓝 (inLabels F χ z) := by
    rw [← he z hz]
    exact inter_mem (extChartAt_source_mem_nhds (I := I) b)
      ((continuousAt_extChartAt (I := I) b).preimage_mem_nhds (hV.mem_nhds hp))
  have hc : ContinuousOn (inLabels F χ) D := (P.inLabels_continuous χ).mono hs
  refine ⟨D ∩ inLabels F χ ⁻¹' W,inter_mem self_mem_nhdsWithin
    ((hc z hz).preimage_mem_nhdsWithin hw),?_⟩
  intro A U hA hn ho hu
  have hsub : A ×ˢ U ⊆ region I J F χ b :=
    fun _ hy => ⟨hs (hu hy).1,(hu hy).2.1⟩
  have hr := P.regular χ hχ b A U hA hn ho hsub
  have hm : MapsTo (extChartAt I b ∘ inLabels F χ) (A ×ˢ U) V :=
    fun _ hy => (hu hy).2.2
  apply (hr.comp hV hd hm).congr
  intro y hy
  have heq : (Y y).val ∈ W := by rw [he y (hu hy).1]; exact (hu hy).2
  change extChartAt R a (Y y) = φ (extChartAt I b (inLabels F χ y))
  rw [← he y (hu hy).1]
  exact (hf (Y y) heq.1 heq.2).2.symm

end Curvature.TimeCut.Structure
