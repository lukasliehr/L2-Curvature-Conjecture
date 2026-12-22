import Curvature.Optical.ClosedData.Coefficients

/-!
# Local extensions of the signed optical coefficients

For `st:x3-098:closed-optical-data`, smoothness of the projected
extensions follows from the ambient connection and the screen projector.
These proofs use no field equation for the chosen open representatives.
-/

open Filter Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Coarea.ExtendsAt

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {S : Set E} {x : E} {f g : E → F}

theorem add (hf : ExtendsAt ∞ S x f) (hg : ExtendsAt ∞ S x g) (hx : x ∈ S) :
    ExtendsAt ∞ S x (f + g) :=
  (hf.pair hg).smooth_comp (u := fun y : F × F => y.1 + y.2) hx (contDiff_fst.add contDiff_snd)

theorem sub (hf : ExtendsAt ∞ S x f) (hg : ExtendsAt ∞ S x g) (hx : x ∈ S) :
    ExtendsAt ∞ S x (f - g) :=
  (hf.pair hg).smooth_comp (u := fun y : F × F => y.1 - y.2) hx (contDiff_fst.sub contDiff_snd)

theorem neg (hf : ExtendsAt ∞ S x f) (hx : x ∈ S) : ExtendsAt ∞ S x (-f) :=
  hf.smooth_comp (u := Neg.neg) hx contDiff_id.neg

theorem log {u : E → ℝ} (h : ExtendsAt ∞ S x u) (hx : x ∈ S) (hu : 0 < u x) :
    ExtendsAt ∞ S x (Real.log ∘ u) :=
  h.postcomp hx isOpen_Ioi hu (contDiffOn_id.log fun _ hr => (ne_of_gt hr))

theorem clm_apply {A : E → F →L[ℝ] G} (h : ExtendsAt ∞ S x A) (hf : ExtendsAt ∞ S x f)
    (hx : x ∈ S) : ExtendsAt ∞ S x (fun y => A y (f y)) :=
  (h.pair hf).smooth_comp (u := fun y : (F →L[ℝ] G) × F => y.1 y.2) hx
    (contDiff_fst.clm_apply contDiff_snd)

theorem clm_comp {A : E → G →L[ℝ] H} {B : E → F →L[ℝ] G} (h : ExtendsAt ∞ S x A)
    (h' : ExtendsAt ∞ S x B) (hx : x ∈ S) : ExtendsAt ∞ S x (fun y => (A y).comp (B y)) :=
  (h.pair h').smooth_comp (u := fun y : (G →L[ℝ] H) × (F →L[ℝ] G) => y.1.comp y.2) hx
    (contDiff_fst.clm_comp contDiff_snd)

theorem bilinearComp {A : E → Chart.Form F} {B C : E → Chart.Lin G F}
    (h : ExtendsAt ∞ S x A) (hb : ExtendsAt ∞ S x B) (hc : ExtendsAt ∞ S x C)
    (hx : x ∈ S) : ExtendsAt ∞ S x (fun y => (A y).bilinearComp (B y) (C y)) := by
  let L : (G →L[ℝ] F →L[ℝ] ℝ) →L[ℝ] (F →L[ℝ] G →L[ℝ] ℝ) :=
    (ContinuousLinearMap.flipₗᵢ ℝ G F ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  let R : Chart.Form G →L[ℝ] Chart.Form G :=
    (ContinuousLinearMap.flipₗᵢ ℝ G G ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  let f := fun y : Chart.Form F × Chart.Lin G F × Chart.Lin G F =>
    y.1.bilinearComp y.2.1 y.2.2
  have he : ContDiff ℝ ∞ f :=
    R.contDiff.comp ((L.contDiff.comp (contDiff_fst.clm_comp contDiff_snd.fst)).clm_comp
      contDiff_snd.snd)
  exact (h.pair (hb.pair hc)).smooth_comp hx he

end Curvature.Coarea.ExtendsAt

namespace Curvature.Optical.ClosedData

open NormalFoliation Atlas Coarea

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {a c : ℝ} (d : ClosedData a c E M) {χ : OpenPartialHomeomorph M E} {p : ℝ × M}

local notation "S" => 𝓘(ℝ,E)
local notation "D" => ℝ × E
local notation "W" => cylinder a c E

variable (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) (hp : p ∈ d.domain) (hx : p.2 ∈ χ.source)
include hχ hp hx

theorem secondIn_ext {Y : D → D} (hY : ExtendsAt ∞ W (coords χ p) Y) :
    ExtendsAt ∞ W (coords χ p) (d.secondIn χ Y) :=
  (d.metricIn_ext hχ hp.1 hx).bilinearComp
    ((d.covIn_ext hχ hp.1 hx hY).clm_comp (d.projIn_ext hχ hp hx) (mem hp.1.1))
      (d.projIn_ext hχ hp hx) (mem hp.1.1)

theorem chiIn_ext : ExtendsAt ∞ W (coords χ p) (d.chiIn χ) :=
  d.secondIn_ext hχ hp hx (d.LIn_ext hχ hp hx)

theorem chiBarIn_ext : ExtendsAt ∞ W (coords χ p) (d.chiBarIn χ) :=
  d.secondIn_ext hχ hp hx (d.BIn_ext hχ hp hx)

theorem kPIn_ext : ExtendsAt ∞ W (coords χ p) (d.kPIn χ) :=
  (d.secondIn_ext hχ hp hx (d.TIn_ext hχ hp.1 hx)).neg (mem hp.1.1)

theorem spaceV_ext : ExtendsAt ∞ W (coords χ p) (fun z => ((0:ℝ),d.VIn χ z)) :=
  (d.VIn_ext hχ hp hx).smooth_comp (u := fun v => ((0:ℝ),v))
    (mem hp.1.1) (contDiff_const.prodMk contDiff_id)

theorem kappaIn_ext : ExtendsAt ∞ W (coords χ p) (d.kappaIn χ) := by
  have hz : coords χ p ∈ W := mem hp.1.1
  have ht := d.covIn_ext hχ hp.1 hx (d.TIn_ext hχ hp.1 hx)
  have he := (d.metricIn_ext hχ hp.1 hx).clm_apply (ht.clm_apply (d.spaceV_ext hχ hp hx) hz) hz
  exact (he.clm_comp (d.projIn_ext hχ hp hx) hz).neg hz

theorem dPIn_ext {f : D → ℝ} (hf : ExtendsAt ∞ W (coords χ p) f) :
    ExtendsAt ∞ W (coords χ p) (d.dPIn χ f) :=
  (hf.derivative (unique d.lt)).clm_comp (d.projIn_ext hχ hp hx) (mem hp.1.1)

theorem log_n_ext : ExtendsAt ∞ W (coords χ p) (Real.log ∘ d.ambient.lapseIn χ) :=
  (d.lapse_ext χ hχ p hp.1 hx).log (mem hp.1.1) (d.positive p.1 hp.1.1 _)

theorem log_b_ext : ExtendsAt ∞ W (coords χ p) (Real.log ∘ d.bIn χ) :=
  (d.bIn_ext hχ hp hx).log (mem hp.1.1) (by rw [d.bIn_eq hχ hp hx]; exact d.b_pos hp)

theorem vIn_ext : ExtendsAt ∞ W (coords χ p) (d.vIn χ) :=
  d.dPIn_ext hχ hp hx (d.log_n_ext hχ hp hx)

theorem kappaBarIn_ext : ExtendsAt ∞ W (coords χ p) (d.kappaBarIn χ) :=
  (d.kappaIn_ext hχ hp hx).sub (d.vIn_ext hχ hp hx) (mem hp.1.1)

theorem zetaIn_ext : ExtendsAt ∞ W (coords χ p) (d.zetaIn χ) :=
  (d.kappaIn_ext hχ hp hx).add (d.dPIn_ext hχ hp hx (d.log_b_ext hχ hp hx)) (mem hp.1.1)

theorem zetaBarIn_ext : ExtendsAt ∞ W (coords χ p) (d.zetaBarIn χ) :=
  (d.kappaBarIn_ext hχ hp hx).neg (mem hp.1.1)

theorem xiIn_ext : ExtendsAt ∞ W (coords χ p) (d.xiIn χ) :=
  ((d.kappaIn_ext hχ hp hx).add (d.vIn_ext hχ hp hx) (mem hp.1.1)).sub
    (d.zetaIn_ext hχ hp hx) (mem hp.1.1)

theorem deltaIn_ext : ExtendsAt ∞ W (coords χ p) (d.deltaIn χ) :=
  ((d.kIn_ext hχ hp.1 hx).clm_apply (d.VIn_ext hχ hp hx) (mem hp.1.1)).clm_apply
    (d.VIn_ext hχ hp hx) (mem hp.1.1)

theorem qIn_ext : ExtendsAt ∞ W (coords χ p) (d.qIn χ) :=
  ((d.log_n_ext hχ hp hx).derivative (unique d.lt)).clm_apply
    (d.spaceV_ext hχ hp hx) (mem hp.1.1)

theorem dIn_ext : ExtendsAt ∞ W (coords χ p) (d.dIn χ) :=
  (d.deltaIn_ext hχ hp hx).sub (d.qIn_ext hχ hp hx) (mem hp.1.1)

theorem nuIn_ext : ExtendsAt ∞ W (coords χ p) (d.nuIn χ) :=
  (d.deltaIn_ext hχ hp hx).add (d.qIn_ext hχ hp hx) (mem hp.1.1)

end Curvature.Optical.ClosedData
