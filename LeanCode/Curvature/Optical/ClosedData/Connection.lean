import Curvature.Optical.ClosedData.Intrinsic
import Curvature.Optical.ClosedData.Curvature

/-!
# The closed ambient connection and the second form

For `st:x3-098:closed-optical-data`, use one-sided jets with arbitrary
ambient inputs, as in the curvature calculation. On the interior the
spatial second form is the given one. Its sign uses the future unit
time normal.
-/

open Filter Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.ClosedData

open NormalFoliation Atlas Coarea
open Chart (Form Lin)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {a c : ℝ} (d : ClosedData a c E M) {χ : OpenPartialHomeomorph M E} {p : ℝ × M}

local notation "S" => 𝓘(ℝ,E)
local notation "D" => ℝ × E

def covIn (χ : OpenPartialHomeomorph M E) (Y : D → D) (z : D) : Lin D D :=
  fderivWithin ℝ Y (cylinder a c E) z + (d.Γ χ z).flip (Y z)

theorem covIn_apply (χ : OpenPartialHomeomorph M E) (Y : D → D) (z u : D) :
    d.covIn χ Y z u = fderivWithin ℝ Y (cylinder a c E) z u + d.Γ χ z u (Y z) := rfl

theorem Γ_ext (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ cylinder a c M) (hx : p.2 ∈ χ.source) :
    ExtendsAt ∞ (cylinder a c E) (coords χ p) (d.Γ χ) := by
  obtain ⟨W,g,hm,hg,he⟩ := d.metricIn_germ hχ hp hx
  exact ⟨Chart.christoffel g,W,hg.isOpen,hm,hg.smooth_christoffel,
    fun _ hz => (d.Γ_eq hg.isOpen hz hg.smooth he).symm⟩

theorem covIn_ext (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ cylinder a c M)
    (hx : p.2 ∈ χ.source) {Y : D → D} (hY : ExtendsAt ∞ (cylinder a c E) (coords χ p) Y) :
    ExtendsAt ∞ (cylinder a c E) (coords χ p) (d.covIn χ Y) := by
  let L : Lin (Lin D (Lin D D)) (Lin D (Lin D D)) :=
    (ContinuousLinearMap.flipₗᵢ ℝ D D D).toContinuousLinearEquiv.toContinuousLinearMap
  have hg := (d.Γ_ext hχ hp hx).smooth_comp (mem hp.1) L.contDiff
  exact ((hY.derivative (unique d.lt)).pair (hg.pair hY)).smooth_comp
    (u := fun y : Lin D D × Lin D (Lin D D) × D => y.1 + y.2.1 y.2.2)
    (mem hp.1) (contDiff_fst.add (contDiff_snd.fst.clm_apply contDiff_snd.snd))

def kIn (χ : OpenPartialHomeomorph M E) (z : D) : Form E :=
  -((spaceL E).precomp ℝ).comp
    ((d.metricIn χ z).comp ((d.covIn χ (d.TIn χ) z).comp (spaceL E)))

theorem kIn_apply (χ : OpenPartialHomeomorph M E) (z : D) (u v : E) :
    d.kIn χ z u v = -d.metricIn χ z (d.covIn χ (d.TIn χ) z (0,u)) (0,v) := rfl

theorem kIn_ext (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ cylinder a c M)
    (hx : p.2 ∈ χ.source) : ExtendsAt ∞ (cylinder a c E) (coords χ p) (d.kIn χ) := by
  have ht := d.covIn_ext hχ hp hx (d.TIn_ext hχ hp hx)
  exact ((d.metricIn_ext hχ hp hx).pair ht).smooth_comp
    (u := fun y : Form D × Lin D D =>
      -((spaceL E).precomp ℝ).comp (y.1.comp (y.2.comp (spaceL E)))) (mem hp.1)
    (contDiff_const.clm_comp (contDiff_fst.clm_comp (contDiff_snd.clm_comp contDiff_const))).neg

theorem kIn_interior (hχ : χ ∈ maximalAtlas S ∞ M) {z : D} (hz : z ∈ Ioo a c ×ˢ χ.target) :
    d.kIn χ z = coefficients χ (d.ambient.second z.1) z.2 := by
  let t : times a c := ⟨z.1,hz.1⟩
  let U := Ioo a c ×ˢ χ.target
  have ho : IsOpen U := isOpen_Ioo.prod χ.open_target
  have hs : cylinder a c E ∈ 𝓝 z :=
    prod_mem_nhds (Icc_mem_nhds hz.1.1 hz.1.2) univ_mem
  have hΓ := d.Γ_eq ho (show z ∈ cylinder a c E ∩ U from
    ⟨mem (Ioo_subset_Icc_self hz.1),hz⟩) (d.ambient.block t hχ).ambient.smooth
    (fun _ hw => (d.metricIn_box t hχ hw.2).symm)
  have he : d.TIn χ = NormalFoliation.normal (d.ambient.lapseIn χ) := by
    funext y
    simp [TIn,NormalFoliation.normal,time]
  ext u v
  rw [d.ambient.second_inChart t hχ hz.1 hz.2,kIn_apply,k_apply,covIn_apply,
    fderivWithin_of_mem_nhds hs,hΓ,d.metricIn_box t hχ hz,he]
  rfl

end Curvature.Optical.ClosedData
