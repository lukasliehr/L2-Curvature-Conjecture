import Curvature.Einstein.Filled
import Curvature.WaveAtlas.Collar.WaveMap
import Curvature.Weighted.MetricGradients

/-!
# Spatial slices of the filled wave

In Theorem 132.29, select the purely spatial words in the first
and second spacetime arrays. Their lengths bound the multi-index
norm with coefficient one, keeping the complete sixteen-entry
Euclidean norm on the metric.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.L2Operator
open scoped Curvature.NormalFoliation
noncomputable section

namespace Curvature.WaveAtlas
open Harmonic (X)
open Einstein (point spacetime entryMap entryEquiv Sym eta)
open Einstein.Filled (Table)
open Einstein.Filled.Low (difference)
open Einstein.Filled.Ordered (Word word_smooth)
local notation "jets" => Einstein.Filled.Ordered.array
open Einstein.EndWaves.Transfer (slice slice_smooth slice_space)
open Einstein.Iteration (openSlab isOpen_openSlab)
open Weighted (LocalSobolev StringIndex ordered directions weight weightedNorm vol)
open Sobolev (axis directional)

set_option maxHeartbeats 470000
set_option synthInstance.maxHeartbeats 120000

namespace EndSize

abbrev E := EuclideanSpace ℝ (Fin 4 × Fin 4)
variable {G : Einstein.X → Sym 4} {Ω : Set Einstein.X} {t : ℝ} {a : ℕ}

def deviation (G : Einstein.X → Sym 4) (t : ℝ) (x : X) :=
  entryMap 4 (G (point t x) - eta)

theorem read (G : Einstein.X → Sym 4) (t : ℝ) :
    deviation G t = entryMap 4 ∘ slice G t - fun _ => entryMap 4 eta :=
  funext fun _ => map_sub _ _ _

theorem drop_constant (u : X → E) (v : X) (vs : List X) (z : E) :
    directional (v :: vs) (u - fun _ => z) = directional (v :: vs) u := by
  induction vs generalizing v with
  | nil =>
    funext x
    exact DFunLike.congr_fun (fderiv_sub_const (𝕜 := ℝ) (x := x) (f := u) z) v
  | cons w vs ih =>
    rw [directional,ih w]
    rfl

variable (ho : IsOpen Ω) (hG : ContDiffOn ℝ ∞ G Ω) (ht : ∀ x, point t x ∈ Ω)
include ho hG ht

theorem smooth : ContDiff ℝ ∞ (deviation G t) := by
  rw [read]
  exact ((entryMap 4).contDiff.comp (slice_smooth ho hG ht)).sub contDiff_const

theorem read_word (l : List (Fin 3)) :
    directional (l.map axis) (entryMap 4 ∘ slice G t) =
      entryMap 4 ∘ slice (directional ((l.map Fin.succ).map axis) G) t := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    let F := directional ((l.map Fin.succ).map axis) G
    have hc : ContDiffOn ℝ ∞ F Ω := word_smooth ho hG _
    funext x
    have hd := ((hc.contDiffAt (ho.mem_nhds (ht x))).differentiableAt (by simp))
    have hs := (slice_smooth ho hc ht).differentiable (by simp) x
    change fderiv ℝ (directional (l.map axis) (entryMap 4 ∘ slice G t)) x (axis i) =
      entryMap 4 (fderiv ℝ F (point t x) (axis i.succ))
    rw [ih,slice_space hd,((entryMap 4).hasFDerivAt.comp x hs.hasFDerivAt).fderiv]
    rfl

theorem entries (σ : StringIndex a) (ha : 0 < a) :
    ∀ᵐ x ∂volume, ‖ordered ⊤ a (deviation G t) x σ‖ =
      ‖jets a G t x (Fin.succ ∘ σ)‖ := by
  have hc : ContDiffOn ℝ a (deviation G t) (⊤ : Weighted.Region) :=
    ((smooth ho hG ht).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)).contDiffOn
  have he := (Weighted.ordered_weak (Weighted.classical_localSobolev hc) le_rfl σ).unique
    (Sobolev.directional_weak hc (by simp [directions]))
  rw [show (volume.restrict ((⊤ : Weighted.Region) : Set X)) = volume from Weighted.vol_top] at he
  filter_upwards [he] with x hx
  rw [hx,read]
  have hl : directions σ ≠ [] := by
    intro he'
    have hh := congrArg List.length he'
    simp [directions] at hh
    omega
  have hd : directional (directions σ) ((entryMap 4 ∘ slice G t) - fun _ => entryMap 4 eta) =
      directional (directions σ) (entryMap 4 ∘ slice G t) := by
    cases he' : directions σ with
    | nil => contradiction
    | cons v vs => exact drop_constant _ v vs _
  rw [hd,show directions σ = (List.ofFn σ).map axis from rfl,read_word ho hG ht]
  have hp : (List.ofFn σ).map Fin.succ = List.ofFn (Fin.succ ∘ σ) := List.map_ofFn
  rw [hp]
  rfl

theorem spatial (a : ℕ) (ha : 0 < a) :
    ∀ᵐ x ∂volume, ‖ordered ⊤ a (deviation G t) x‖ ≤ ‖jets a G t x‖ := by
  let e : StringIndex a ↪ Word a :=
    ⟨fun σ => Fin.succ ∘ σ,fun σ τ he => funext fun i => Fin.succ_injective _ (congrFun he i)⟩
  filter_upwards [ae_all_iff.mpr fun σ => entries ho hG ht σ ha] with x hx
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (Finset.univ.map e)) (fun _ _ _ => sq_nonneg _))
  rw [Finset.sum_map]
  exact Finset.sum_le_sum fun σ _ => (congrArg (· ^ 2) (hx σ)).le

omit ho hG ht in
theorem restrict {Ω : Weighted.Region} {u : X → E} (hu : LocalSobolev ⊤ 2 u) :
    weightedNorm Ω 2 (-1/2) u ≤ weightedNorm ⊤ 2 (-1/2) u := by
  apply ENNReal.rpow_le_rpow _ (by norm_num : (0:ℝ) ≤ 1/2)
  apply Finset.sum_le_sum
  intro α _
  rw [eLpNorm_congr_ae (hu.weightedPartial_restrict (le_top : Ω ≤ ⊤) α)]
  exact pow_le_pow_left₀ zero_le (eLpNorm_mono_measure _ (Measure.restrict_mono_set _
    (show (Ω:Set X) ⊆ (↑(⊤ : Weighted.Region) : Set X) from subset_univ _))) _

omit ho hG ht in
theorem table {T B : ℝ} (h : Table T G B) (ht : t ∈ Icc (-T) T) :
    eLpNorm (weight⁻¹ • difference G t) 2 volume + eLpNorm (jets 1 G t) 2 volume +
      eLpNorm (weight • jets 2 G t) 2 volume ≤ ENNReal.ofReal B := by
  have hh := ENNReal.ofReal_le_ofReal (h.weighted t ht)
  have hi := (Einstein.EndWaves.Transfer.Bound.unweighted (h.first.memSobolev 2 ht)).mem
  rwa [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (h.metric t ht).2.ne,ENNReal.ofReal_toReal hi.2.ne,
    ENNReal.ofReal_toReal (h.second t ht).2.ne] at hh

theorem norm_le {T B : ℝ} (h : Table T G B) (ht' : t ∈ Icc (-T) T) :
    weightedNorm ⊤ 2 (-1/2) (deviation G t) ≤ ENNReal.ofReal B := by
  have hd : LocalSobolev ⊤ 2 (deviation G t) :=
    Weighted.classical_localSobolev ((smooth ho hG ht).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).contDiffOn
  have he : eLpNorm (fun x => (weight x)⁻¹ • deviation G t x) 2 volume =
      eLpNorm (weight⁻¹ • difference G t) 2 volume := by
    refine eLpNorm_congr_norm_ae (.of_forall fun x => ?_)
    rw [read,Pi.smul_apply',Pi.inv_apply,norm_smul,norm_smul]
    rfl
  have hb : eLpNorm (ordered ⊤ 1 (deviation G t)) 2 volume ≤ eLpNorm (jets 1 G t) 2 volume :=
    eLpNorm_mono_ae (spatial ho hG ht 1 one_pos)
  have hc : eLpNorm (fun x => weight x • ordered ⊤ 2 (deviation G t) x) 2 volume ≤
      eLpNorm (weight • jets 2 G t) 2 volume := by
    apply eLpNorm_mono_ae
    filter_upwards [spatial ho hG ht 2 (by decide)] with x hx
    rw [Pi.smul_apply',norm_smul,norm_smul]
    exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
  apply (ENNReal.pow_le_pow_left_iff (by decide : (2:ℕ) ≠ 0)).mp
  have hu := hd.h2_array.1
  rw [he] at hu
  refine hu.trans ((add_le_add (add_le_add le_rfl (pow_le_pow_left₀ zero_le hb 2))
    (pow_le_pow_left₀ zero_le hc 2)).trans ?_)
  refine le_trans ?_ (pow_le_pow_left₀ zero_le (table h ht') 2)
  rw [← ENNReal.rpow_two,← ENNReal.rpow_two,← ENNReal.rpow_two,← ENNReal.rpow_two]
  exact (add_le_add (ENNReal.add_rpow_le_rpow_add _ _ (by norm_num)) le_rfl).trans
    (ENNReal.add_rpow_le_rpow_add _ _ (by norm_num))

end EndSize

theorem end_size {p : CollarParameters} {D : MaximalData}
    {d : NormalFoliation.Data (E := X) p.interval D.M} {ψ U} (χ : WaveMap d ψ U)
    {T B : ℝ} {G : Einstein.X → Sym 4} (h : Table T G B) (hT : 0 < T)
    (hG : ContDiffOn ℝ ∞ G (openSlab (2*T))) (s : p.interval)
    (hs : s.val ∈ Set.Icc (-T) T)
    (he : ∀ y ∈ Weighted.exterior (2*p.R'), χ.G (point s.val y) = G (point s.val y)) :
    χ.endSize s.val ≤ ENNReal.ofReal B := by
  have ho := isOpen_openSlab (2*T)
  have ht (x : X) : point s.val x ∈ openSlab (2*T) := by
    change -(2*T) < s.val ∧ s.val < 2*T
    constructor <;> linarith [hs.1,hs.2]
  have hd : LocalSobolev ⊤ 2 (EndSize.deviation G s.val) :=
    Weighted.classical_localSobolev ((EndSize.smooth ho hG ht).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).contDiffOn
  let Ω := Weighted.exterior (2*p.R')
  have hx : EndSize.deviation G s.val =ᵐ[vol Ω] χ.deviation s.val := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    rw [WaveMap.deviation,EndSize.deviation,he x hx]
  rw [WaveMap.endSize,← (hd.restrict (le_top : Ω ≤ ⊤)).norm_congr hx]
  exact (EndSize.restrict hd).trans (EndSize.norm_le ho hG ht h hs)

end Curvature.WaveAtlas
