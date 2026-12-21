import Curvature.Initial.ForcedStrip.Variation
import Curvature.Initial.ForcedStrip.Phase

/-!
# Local extensions of fields on moving closed strips

In Definition 49.5 (`st:initial-angular:setting`), the ambient
point stays fixed when the direction varies. The extension is
only required to agree with the given quantities on their joint
domain. Its ordinary spatial differential gives the actual within
differential, also at the caps.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Initial.ForcedStrip

open Angular (Sphere)
open Parabolic.Graph (Ambient)

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

def JointRegular (F : Phase) (A : Sphere → Ambient → E) : Prop :=
  ∀ w x, x ∈ F.S w → ∃ (O : Set (Ambient × Ambient)) (v : Ambient × Ambient → E),
    IsOpen O ∧ (x,w.val) ∈ O ∧ ContDiffOn ℝ ∞ v O ∧
    ∀ z y, y ∈ F.S z → (y,z.val) ∈ O → v (y,z.val) = A z y

namespace JointRegular

variable {F : Phase} {A : Sphere → Ambient → E} {B : Sphere → Ambient → G}

theorem constant (v : E) : JointRegular F (fun _ _ => v) :=
  fun _ _ _ => ⟨univ,fun _ => v,isOpen_univ,mem_univ _,contDiffOn_const,fun _ _ _ _ => rfl⟩

theorem fixed {f : Ambient → E} (h : ContDiff ℝ ∞ f) : JointRegular F (fun _ => f) :=
  fun _ _ _ => ⟨univ,f ∘ Prod.fst,isOpen_univ,mem_univ _,
    (h.comp contDiff_fst).contDiffOn,fun _ _ _ _ => rfl⟩

theorem restrict (h : JointRegular F A) (w : Sphere) : Regular (F.S w) (A w) := by
  intro x hx
  obtain ⟨O,v,ho,hxO,hv,he⟩ := h w x hx
  let L : Ambient → Ambient × Ambient := fun y => (y,w.val)
  have hc : ContDiff ℝ ∞ L := contDiff_id.prodMk contDiff_const
  exact ⟨L ⁻¹' O,v ∘ L,ho.preimage hc.continuous,hxO,
    hv.comp hc.contDiffOn (mapsTo_preimage _ _),fun _ hy => he w _ hy.2 hy.1⟩

theorem pair (h : JointRegular F A) (k : JointRegular F B) :
    JointRegular F (fun w x => (A w x,B w x)) := by
  intro w x hx
  obtain ⟨O,v,ho,hxO,hv,he⟩ := h w x hx
  obtain ⟨U,u,hu,hxU,hh,hh'⟩ := k w x hx
  exact ⟨O ∩ U,fun z => (v z,u z),ho.inter hu,⟨hxO,hxU⟩,
    (hv.mono inter_subset_left).prodMk (hh.mono inter_subset_right),
    fun z y hy h' => Prod.ext (he z y hy h'.1) (hh' z y hy h'.2)⟩

theorem post (h : JointRegular F A) {φ : E → G} (hφ : ContDiff ℝ ∞ φ) :
    JointRegular F (fun w x => φ (A w x)) := by
  intro w x hx
  obtain ⟨O,v,ho,hxO,hv,he⟩ := h w x hx
  exact ⟨O,φ ∘ v,ho,hxO,hφ.comp_contDiffOn hv,
    fun z y hy hz => congrArg φ (he z y hy hz)⟩

theorem add {B : Sphere → Ambient → E} (h : JointRegular F A) (k : JointRegular F B) :
    JointRegular F (fun w x => A w x + B w x) :=
  (h.pair k).post (contDiff_fst.add contDiff_snd)

theorem sub {B : Sphere → Ambient → E} (h : JointRegular F A) (k : JointRegular F B) :
    JointRegular F (fun w x => A w x - B w x) :=
  (h.pair k).post (contDiff_fst.sub contDiff_snd)

theorem smul {a : Sphere → Ambient → ℝ} (h : JointRegular F a) (k : JointRegular F B) :
    JointRegular F (fun w x => a w x • B w x) :=
  (h.pair k).post (contDiff_fst.smul contDiff_snd)

theorem apply {L : Sphere → Ambient → E →L[ℝ] G} (h : JointRegular F L)
    (k : JointRegular F A) :
    JointRegular F (fun w x => L w x (A w x)) :=
  (h.pair k).post (contDiff_fst.clm_apply contDiff_snd)

theorem inv_sqrt {a : Sphere → Ambient → ℝ} (h : JointRegular F a)
    (hp : ∀ w x, x ∈ F.S w → 0 < a w x) :
    JointRegular F (fun w x => (Real.sqrt (a w x))⁻¹) := by
  intro w x hx
  obtain ⟨O,v,ho,hxO,hv,he⟩ := h w x hx
  let V := O ∩ {z | 0 < v z}
  have hV : IsOpen V := by
    refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
    have ht := (hv.continuousOn.continuousAt (ho.mem_nhds hz.1)).eventually
      (lt_mem_nhds (show 0 < v z from hz.2))
    exact inter_mem (ho.mem_nhds hz.1) ht
  have ha (z) (hz : z ∈ V) : 0 < v z := hz.2
  refine ⟨V,fun z => (Real.sqrt (v z))⁻¹,hV,⟨hxO,?_⟩,
    ((hv.mono (show V ⊆ O from inter_subset_left)).sqrt
      (fun z hz => (ha z hz).ne')).inv
      (fun z hz => (Real.sqrt_pos.mpr (ha z hz)).ne'),?_⟩
  · change 0 < v (x,w.val)
    rw [he w x hx hxO]
    exact hp w x hx
  · intro z y hy hz
    dsimp only
    rw [he z y hy hz.1]

theorem differential (h : JointRegular F A) :
    JointRegular F (fun w x => fderivWithin ℝ (A w) (F.S w) x) := by
  intro w x hx
  obtain ⟨O,v,ho,hxO,hv,he⟩ := h w x hx
  let L := ContinuousLinearMap.inl ℝ Ambient Ambient
  refine ⟨O,fun z => (fderiv ℝ v z).comp L,ho,hxO,
    (hv.fderiv_of_isOpen ho (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_comp contDiffOn_const,?_⟩
  intro z y hy hz
  have hg := hasFDerivAt_prodMk_left (𝕜 := ℝ) y z.val
  have hd := ((hv.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have hh : A z =ᶠ[𝓝[F.S z] y] (v ∘ fun q => (q,z.val)) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (hg.continuousAt.preimage_mem_nhds (ho.mem_nhds hz))] with q hq hq'
    exact (he z q hq hq').symm
  dsimp only
  rw [hh.fderivWithin_eq_of_mem hy]
  exact ((hd.comp y hg).hasFDerivWithinAt.fderivWithin (F.unique z y hy)).symm

theorem array {ι : Type*} [Fintype ι] {u : Sphere → Ambient → EuclideanSpace ℝ ι}
    (h : ∀ i, JointRegular F (fun w x => u w x i)) : JointRegular F u := by
  intro w x hx
  choose O v ho hxO hv he using fun i => h i w x hx
  refine ⟨⋂ i, O i,fun z => WithLp.toLp 2 fun i => v i z,isOpen_iInter_of_finite ho,
    mem_iInter.mpr hxO,(contDiffOn_piLp 2).mpr fun i => (hv i).mono (iInter_subset _ i),?_⟩
  exact fun z y hy hz => PiLp.ext fun i => he i z y hy (mem_iInter.mp hz i)

end JointRegular
end Curvature.Initial.ForcedStrip
