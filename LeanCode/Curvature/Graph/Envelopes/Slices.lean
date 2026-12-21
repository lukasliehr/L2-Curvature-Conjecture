import Curvature.Graph.Envelopes.Basic
import Curvature.Graph.Ambient.Jets

/-!
# The filled metric and its full ordered jets

The time slices below come from the packet underlying the collar.
We carry the exterior weight on the second and first jets at
exponents two and six, respectively.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Graph.Envelopes

open Harmonic (X)
open WaveAtlas (Layout Input)
open WaveAtlas.Construction (Plan Output)
open Strip (maximum maximum_nonneg maximum_continuous)
open Einstein (point Sym entryEquiv)
open Einstein.Iteration (openSlab isOpen_openSlab point_mem_openSlab)
open Einstein.Filled.Ordered (RealBound array word_smooth)
open Sobolev (Hs directional axis)

theorem slice_l2 {j : ℕ} {a D t : ℝ} {G : Einstein.X → Sym 4}
    (h : RealBound j 2 (by norm_num) (Icc (-a) a) G D) (ht : t ∈ Icc (-a) a) :
    eLpNorm (array j G t) 2 volume ≤ ENNReal.ofReal D := by
  obtain ⟨w,_,hw⟩ := h
  obtain ⟨he,hb⟩ := hw t ht
  have hh : ‖Hs.realPhysical (by norm_num : (0:ℝ) ≤ 2) (w t)‖ ≤ D := by
    rw [Hs.realPhysical_norm]
    exact (Hs.physical_norm_le _ _).trans hb
  have hl := ENNReal.ofReal_le_ofReal hh
  rw [Lp.norm_def,ENNReal.ofReal_toReal (Lp.memLp _).2.ne,eLpNorm_congr_ae he] at hl
  exact hl

theorem weighted_slices {a D t : ℝ} {G : Einstein.X → Sym 4}
    (h : Einstein.Filled.Table a G D) (ht : t ∈ Icc (-a) a) :
    eLpNorm (Weighted.weight • array 2 G t) 2 volume +
      eLpNorm (Weighted.weight • array 1 G t) 6 volume ≤ ENNReal.ofReal D := by
  have he {f : ℝ → ℝ} (hb : BddAbove (f '' Icc (-a) a)) :
      f t ≤ Einstein.Filled.supremum a f := le_csSup hb (mem_image_of_mem f ht)
  have ha := ENNReal.toReal_nonneg.trans (he h.bddSix)
  have hb := (Einstein.Iteration.size_nonneg _ _).trans (he h.bddFirst)
  have hc := ENNReal.toReal_nonneg.trans (he h.bddMetric)
  have hd := he h.bddSecond
  have hs := he h.bddSlope
  have hh := h.bound
  unfold Einstein.Filled.supremum at ha hb hc hd hs
  unfold Einstein.Filled.lowSum Einstein.Filled.supremum Einstein.Iteration.pathSize at hh
  have h₂ := (h.second _ ht).2.ne
  have h₆ := (h.slope _ ht).2.ne
  rw [← ENNReal.ofReal_toReal (ENNReal.add_ne_top.mpr ⟨h₂,h₆⟩),ENNReal.toReal_add h₂ h₆]
  exact ENNReal.ofReal_le_ofReal (by linarith only [hh,ha,hb,hc,hd,hs])

theorem entry_word {G : Einstein.X → Sym 4} {a : ℝ} (hg : ContDiffOn ℝ ∞ G (openSlab a))
    (w : List (Fin 4)) {z : Einstein.X} (hz : z ∈ openSlab a) :
    directional (w.map axis) (entryEquiv 4 ∘ G) z =
      entryEquiv 4 (directional (w.map axis) G z) := by
  induction w generalizing z with
  | nil => rfl
  | cons i l ih =>
    let F := directional (l.map axis) G
    have hc : ContDiffOn ℝ ∞ F (openSlab a) := word_smooth (isOpen_openSlab a) hg _
    have hd := ((hc.contDiffAt ((isOpen_openSlab _).mem_nhds hz)).differentiableAt (by simp))
    have he : directional (l.map axis) (entryEquiv 4 ∘ G) =ᶠ[𝓝 z] entryEquiv 4 ∘ F :=
      ((isOpen_openSlab _).eventually_mem hz).mono fun _ hy => ih hy
    change fderiv ℝ (directional (l.map axis) (entryEquiv 4 ∘ G)) z (axis i) =
      entryEquiv 4 (fderiv ℝ F z (axis i))
    rw [he.fderiv_eq,((entryEquiv 4).hasFDerivAt.comp z hd.hasFDerivAt).fderiv]
    rfl

theorem ambient_jet {G : Einstein.X → Sym 4} {a t : ℝ} (hg : ContDiffOn ℝ ∞ G (openSlab a))
    (j : ℕ) (ht : t ∈ Ioo (-a) a) (x : X) :
    Ambient.jet j (entryEquiv 4 ∘ G) (point t x) = array j G t x :=
  PiLp.ext fun w => entry_word hg (List.ofFn w) (point_mem_openSlab ht x)

local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] {r R Λ M : ℝ} {N : ℕ} {L : Layout Y r R N}
    {B : ℕ → ℝ} {Z : Plan L Λ M}

def sliceCost (Z : Plan L Λ M) (B : ℕ → ℝ) (j : ℕ) :=
  max 0 (Z.c.high j 2 (L.cutoffs.fillOrder M B (j+1)))

theorem sliceCost_nonneg (Z : Plan L Λ M) (B : ℕ → ℝ) (j : ℕ) :
    0 ≤ sliceCost Z B j := le_max_left _ _

theorem sliceCost_congr (Z : Plan L Λ M) (B B' : ℕ → ℝ) (j : ℕ)
    (he : ∀ k, 3 ≤ k → k ≤ j+1 → B k = B' k) : sliceCost Z B j = sliceCost Z B' j := by
  rw [sliceCost,sliceCost,L.cutoffs.fillOrder_congr M B (j+1) he]

variable [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y] [NoncompactSpace Y]
    {A : Type*} {P : Input L A Λ M B} (O : Output Z P) (α : A)

def endField := O.W.Q.G α none
def packed := entryEquiv 4 ∘ endField O α

theorem end_smooth : ContDiffOn ℝ ∞ (endField O α) (openSlab (2*Z.c.aW)) :=
  (O.W.packet α none).solves.smooth

theorem packed_smooth : ContDiffOn ℝ ∞ (packed O α) (openSlab Z.c.a) :=
  (entryEquiv 4).contDiff.comp_contDiffOn ((end_smooth O α).mono fun z hz => by
    change z 0 ∈ Ioo (-Z.c.a) Z.c.a at hz
    change z 0 ∈ Ioo (-(2*Z.c.aW)) (2*Z.c.aW)
    constructor <;> linarith [hz.1,hz.2,Z.c.a_pos,Z.c.twice_lt,Z.c.T_lt])

omit [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y] [NoncompactSpace Y] in
theorem wave_time {t : ℝ} (ht : t ∈ Icc (-Z.c.aW) Z.c.aW) :
    t ∈ Ioo (-(2*Z.c.aW)) (2*Z.c.aW) := by
  constructor <;> linarith [ht.1,ht.2,Z.c.positive]

omit [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y] [NoncompactSpace Y] in
theorem half_time {t : ℝ} (ht : t ∈ Icc (-(Z.c.a/2)) (Z.c.a/2)) :
    t ∈ Icc (-Z.c.aW) Z.c.aW := by
  constructor <;> linarith [ht.1,ht.2,Z.c.a_pos,Z.c.twice_lt,Z.c.T_lt]

theorem packet_slice {j : ℕ} (hj : 1 ≤ j) {t : ℝ} (ht : t ∈ Icc (-Z.c.aW) Z.c.aW) :
    eLpNorm (array j (endField O α) t) 2 volume ≤ ENNReal.ofReal (sliceCost Z B j) := by
  have hb := slice_l2 ((O.W.packet α none).high j hj 2 (by norm_num)) ht
  rw [WaveAtlas.Construction.Constants.jet_order hj] at hb
  exact hb.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))

theorem packet_weighted {t : ℝ} (ht : t ∈ Icc (-Z.c.aW) Z.c.aW) :
    eLpNorm (Weighted.weight • array 2 (endField O α) t) 2 volume +
      eLpNorm (Weighted.weight • array 1 (endField O α) t) 6 volume ≤ ENNReal.ofReal Z.c.S :=
  (weighted_slices (O.W.packet α none).table ht).trans (ENNReal.ofReal_le_ofReal
    (WaveAtlas.Construction.low_bound Z.c P α none))

theorem height_eq (j : ℕ) (x : X) {t : ℝ} (ht : t ∈ Strip.times Z) :
    Strip.height O α none j x t = ‖Ambient.jet j (packed O α) (Strip.path O α none (t,x))‖ := by
  let y := Strip.spatial O α none (t,x)
  have hw := Strip.time_mem Z ht
  have ht' : t ∈ Ioo (-(2*Z.c.aW)) (2*Z.c.aW) := by
    constructor <;> linarith [hw.1,hw.2,Z.c.a_pos,Z.c.twice_lt,Z.c.T_lt]
  change ‖WaveAtlas.JetBounds.entries j (Strip.matrix O α none) (point t y)‖ =
    ‖Ambient.jet j (entryEquiv 4 ∘ endField O α) (point t y)‖
  rw [Strip.end_matrix,ambient_jet (end_smooth O α) j ht']
  exact WaveAtlas.JetBounds.norm_entries (isOpen_openSlab _) (end_smooth O α) j
    (point_mem_openSlab ht' y)

theorem maximum_eq (j : ℕ) (x : X) :
    maximum O α none j x =
      Ambient.maximum j (packed O α) (Strip.spatial O α none) (Strip.width Z) x := by
  refine congrArg sSup (Set.image_congr ?_)
  intro t ht
  exact height_eq O α j x ht

end Curvature.Graph.Envelopes
