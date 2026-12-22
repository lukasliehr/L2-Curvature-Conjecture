import Curvature.Exterior.Column.Physical.Basic

/-!
# Cartesian germs of a map on a closed time cut

In Step 2 of `st:fd094-1:comparison` compose the forward chart of the
cut with the representative of the map. This gives an open smooth
extension even at a cap. Differentiating on the cut relates its full
differential to the derivative within the original physical column.
-/

open Filter Metric Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Exterior.Column.Cartesian

open Einstein (X SpatialVector Sym)
open Einstein.BottomConstraints (Data domain domain_unique)

local notation "D₄" => 𝓘(ℝ,X)
local notation "R" => (𝓡∂ 4)

variable {S : ℝ} {n : X → ℝ} {g : X → Sym 3} {d : Data S univ n g}
  (C : TimeCut.Structure D₄ clock (interval d)) {Y : Carrier d → X} {F : X → X}

theorem extension (he : ∀ q : Carrier d, F q.val = Y q) :
    letI := C.charts
    HasChartExtensions R D₄ Y →
    ∀ q : Carrier d, Coarea.ExtendsAt ∞ (domain S univ) q.val F := by
  letI := C.charts
  intro h q
  obtain ⟨φ,U,ho,hm,hφ,ha⟩ :=
    C.forward q q q.val (mem_extChartAt_source _) (mem_extChartAt_source _)
  obtain ⟨ψ,V,H⟩ := h q q (Y q) (mem_extChartAt_source _) (mem_extChartAt_source _)
  rw [extChartAt_model_space_eq_id] at hm ha
  have hc : φ q.val = extChartAt R q q := (ha q (mem_univ _) hm).2
  refine ⟨ψ ∘ φ,U ∩ φ ⁻¹' V,hφ.continuousOn.isOpen_inter_preimage ho H.isOpen,
    ⟨hm,show φ q.val ∈ V from hc.symm ▸ H.mem⟩,
    H.smooth.comp (hφ.mono inter_subset_left) inter_subset_right,?_⟩
  intro z hz
  let p : Carrier d := ⟨z,hz.1.1⟩
  obtain ⟨hp,hp'⟩ := ha p (mem_univ _) hz.2.1
  change φ z = extChartAt R q p at hp'
  have hv : φ z ∈ V := hz.2.2
  have he' := H.agrees p hp (hp' ▸ hv)
  rw [extChartAt_model_space_eq_id] at he'
  exact (congrArg ψ hp').trans (he'.trans (he p).symm)

theorem derivative (he : ∀ q : Carrier d, F q.val = Y q) {U : Set SpatialVector}
    (hu : IsOpen U) (q : Carrier d) (hq : q.val ∈ domain S U)
    (hx : Coarea.ExtendsAt ∞ (domain S univ) q.val F) :
    letI := C.charts
    ∀ v : TangentSpace R q,
      fderivWithin ℝ F (domain S U) q.val (mfderiv R D₄ Subtype.val q v) =
        mvfderiv R Y q v := by
  letI := C.charts
  letI := C.manifold
  obtain ⟨φ,V,ho,hm,hφ,ha⟩ := hx
  have hd := (hφ.contDiffAt (ho.mem_nhds hm)).differentiableAt (by simp)
  have he₁ : φ =ᶠ[𝓝[domain S U] q.val] F := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hm)]
      with z hz hv
    exact ha ⟨⟨hz.1,mem_univ _⟩,hv⟩
  have he₂ : φ ∘ (Subtype.val : Carrier d → X) =ᶠ[𝓝 q] Y := by
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
      (ho.mem_nhds hm)] with p hp
    exact (ha ⟨carrier_mem d p,hp⟩).trans (he p)
  have hm' := he₂.mfderiv_eq (I := R) (I' := D₄)
  rw [mfderiv_comp q hd.mdifferentiableAt (C.smooth.mdifferentiable (by simp) q),
    mfderiv_eq_fderiv] at hm'
  intro v
  rw [← he₁.fderivWithin_eq (ha ⟨carrier_mem d q,hm⟩),
    fderivWithin_eq_fderiv (domain_unique d.duration hu q.val hq) hd]
  exact DFunLike.congr_fun hm' v

end Curvature.Exterior.Column.Cartesian
