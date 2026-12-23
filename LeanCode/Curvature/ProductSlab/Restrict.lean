import Curvature.ProductSlab.PullbackMeasure
import Curvature.ProductSlab.Volume

/-!
# Restriction of the normal product to a smaller window

For `st:fd156-1:product` and `st:fd156-1:faces`. For windows `V ⊆ W` the inclusion
`V × ℝ³ → W × ℝ³` carries metric, frame, connection matrices, lapse, slice norms, phases and
face derivatives of the smaller window to the ones of the larger window. The spacetime measure
and the level measures of the smaller window are the restrictions of the ones of the larger.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space Sphere)
open Angular.Frequency (Sign)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock)
open Optical.ReferenceCut

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model
local notation "S₃" => 𝓘(ℝ,Space)

section Inclusion

variable {K J : Time.Domain} (hK : K.carrier ⊆ J.carrier)

theorem cut_embedding : Topology.IsEmbedding (cut hK : K × Space → J × Space) :=
  Topology.IsEmbedding.of_comp (cut_smooth hK).continuous incl_continuous
    (incl_embedding (J := K))

theorem cut_mem_range {q : J × Space} (hq : q.1.val ∈ K.carrier) : q ∈ range (cut hK) :=
  ⟨(⟨q.1.val,hq⟩,q.2),rfl⟩

theorem cut_range : range (cut hK) = {q : J × Space | q.1.val ∈ K.carrier} :=
  Subset.antisymm (by rintro _ ⟨q,rfl⟩; exact q.1.property) fun _ => cut_mem_range hK

theorem time_measurable (J : Time.Domain) {s : Set ℝ} (hs : MeasurableSet s) :
    MeasurableSet {q : J × Space | q.1.val ∈ s} :=
  (measurable_subtype_coe.comp measurable_fst) hs

theorem cut_measurableEmbedding : MeasurableEmbedding (cut hK : K × Space → J × Space) :=
  (cut_embedding hK).measurableEmbedding (by
    rw [cut_range]
    exact time_measurable J K.connected.measurableSet)

theorem inclusion_measurableEmbedding : MeasurableEmbedding (K.inclusion hK) := by
  have hi : Topology.IsEmbedding (K.inclusion hK) := Topology.IsEmbedding.inclusion hK
  refine hi.measurableEmbedding ?_
  have he : range (K.inclusion hK) = {r : J | r.val ∈ K.carrier} :=
    Subset.antisymm (by rintro _ ⟨r,rfl⟩; exact r.property) fun r hr => ⟨⟨r.val,hr⟩,rfl⟩
  rw [he]
  exact measurable_subtype_coe K.connected.measurableSet

end Inclusion

variable {S : ℝ} {V W : Window S} (h : V.J.carrier ⊆ W.J.carrier)

theorem Window.dt_cut : V.dt.map (V.J.inclusion h) = W.dt.restrict {r | r.val ∈ V.J.carrier} := by
  have hc (U : Window S) (s : Set U.J) (hs : MeasurableSet s) :
      U.dt s = volume (Subtype.val '' s) :=
    Measure.comap_apply _ Subtype.val_injective
      (fun s hs => measurableSet_Icc.subtype_image hs) _ hs
  ext s hs
  have hm : MeasurableSet {r : W.J | r.val ∈ V.J.carrier} :=
    measurable_subtype_coe measurableSet_Icc
  rw [Measure.map_apply (inclusion_measurableEmbedding h).measurable hs,Measure.restrict_apply hs,
    hc _ _ ((inclusion_measurableEmbedding h).measurable hs),hc _ _ (hs.inter hm)]
  refine congrArg _ (Subset.antisymm ?_ ?_)
  · rintro _ ⟨r,hr,rfl⟩
    exact ⟨V.J.inclusion h r,⟨hr,r.property⟩,rfl⟩
  · rintro _ ⟨r,⟨hr,hr'⟩,rfl⟩
    exact ⟨⟨r.val,hr'⟩,hr,rfl⟩

namespace Framed

variable (D : Framed S) {f : W.J × Space → ℝ}

theorem metric_cut : D.metric V = inducedField A A (cut h) (D.metric W) := by
  funext q
  ext u v
  have hd := mfderiv_comp q ((cut_smooth (D.le W)).mdifferentiable (by simp) (cut h q))
    ((cut_smooth h).mdifferentiable (by simp) q)
  exact congrArg₂ (fun x y => D.G (D.into V q) x y) (DFunLike.congr_fun hd u)
    (DFunLike.congr_fun hd v)

theorem frame_cut (q : V.J × Space) (μ : Fin 4) :
    mfderiv A A (cut h) q ((D.setting V).e μ q) = (D.setting W).e μ (cut h q) := by
  apply ((D.etale W).invertible (cut h q)).injective
  have hd := mfderiv_comp q ((cut_smooth (D.le W)).mdifferentiable (by simp) (cut h q))
    ((cut_smooth h).mdifferentiable (by simp) q)
  exact (DFunLike.congr_fun hd _).symm.trans
    ((D.setting_frame V q μ).trans (D.setting_frame W (cut h q) μ).symm)

theorem n_cut (q : V.J × Space) : D.n V q = D.n W (cut h q) :=
  (D.n_into V q).trans (D.n_into W (cut h q)).symm

/-- The frame derivatives of a scalar restrict. -/
theorem D_cut (hf : MDifferentiable A 𝓘(ℝ,ℝ) f) (q : V.J × Space) (μ : Fin 4) :
    Connection.D A ((D.setting V).e μ) (f ∘ cut h) q =
      Connection.D A ((D.setting W).e μ) f (cut h q) :=
  ((cut_etale h).deriv hf q _).trans (congrArg (mvfderiv A f (cut h q)) (D.frame_cut h q μ))

theorem T_cut (hf : MDifferentiable A 𝓘(ℝ,ℝ) f) (q : V.J × Space) :
    (D.setting V).T (f ∘ cut h) q = (D.setting W).T f (cut h q) := D.D_cut h hf q 0

theorem d_cut (hf : MDifferentiable A 𝓘(ℝ,ℝ) f) (q : V.J × Space) :
    (D.setting V).d (f ∘ cut h) q = (D.setting W).d f (cut h q) :=
  funext fun i => D.D_cut h hf q i.succ

/-- The connection matrices of a window are the ones of the product. -/
theorem A_into (W : Window S) (μ : Fin 4) (q : W.J × Space) :
    (D.setting W).A μ q = D.frame.A μ (D.into W q) :=
  (D.etale W).A_map D.frame (D.setting W) (D.setting_frame W) q μ

theorem A_cut (μ : Fin 4) (q : V.J × Space) :
    (D.setting V).A μ q = (D.setting W).A μ (cut h q) :=
  (D.A_into V μ q).trans (D.A_into W μ (cut h q)).symm

theorem k_cut (i j : Fin 3) (q : V.J × Space) :
    (D.setting V).k i j q = (D.setting W).k i j (cut h q) :=
  ((D.etale V).k_map D.frame (D.setting V) (D.setting_frame V) q i j).trans
    ((D.etale W).k_map D.frame (D.setting W) (D.setting_frame W) (cut h q) i j).symm

theorem a_cut (i : Fin 3) (q : V.J × Space) :
    (D.setting V).a i q = (D.setting W).a i (cut h q) :=
  ((D.etale V).a_map D.frame (D.setting V) (D.setting_frame V) q i).trans
    ((D.etale W).a_map D.frame (D.setting W) (D.setting_frame W) (cut h q) i).symm

theorem box_cut (hf : SmoothScalar A f) (q : V.J × Space) :
    (D.setting V).box (f ∘ cut h) q = (D.setting W).box f (cut h q) := by
  have H : ∀ (G : BilinearField A (V.J × Space)) (C : Connection.Setting A G (cutClock V.J)),
      G = inducedField A A (cut h) (D.metric W) →
      (∀ q μ, mfderiv A A (cut h) q (C.e μ q) = (D.setting W).e μ (cut h q)) →
      C.box (f ∘ cut h) q = (D.setting W).box f (cut h q) := by
    rintro _ C rfl hC
    exact (cut_etale h).box_map (D.setting W) C hC q hf
  exact H _ _ (D.metric_cut h) (D.frame_cut h)

theorem bulk_cut (hf : SmoothScalar A f) (q : V.J × Space) :
    Atoms.bulk (D.setting V) (f ∘ cut h) q = Atoms.bulk (D.setting W) f (cut h q) := by
  have H : ∀ (G : BilinearField A (V.J × Space)) (C : Connection.Setting A G (cutClock V.J)),
      G = inducedField A A (cut h) (D.metric W) →
      (∀ q μ, mfderiv A A (cut h) q (C.e μ q) = (D.setting W).e μ (cut h q)) →
      Atoms.bulk C (f ∘ cut h) q = Atoms.bulk (D.setting W) f (cut h q) := by
    rintro _ C rfl hC
    exact (cut_etale h).bulk_map (D.setting W) C hC q hf
  exact H _ _ (D.metric_cut h) (D.frame_cut h)

/-- Slice norms of a restriction are the slice norms at the same times. -/
theorem norm_cut {E : Type*} [ENorm E] (p : ℝ≥0∞) (F : W.J × Space → E) (r : V.J) :
    D.norm V p (F ∘ cut h) r = D.norm W p F (V.J.inclusion h r) := rfl

theorem iSup_norm_cut {E : Type*} [ENorm E] (p : ℝ≥0∞) (F : W.J × Space → E) :
    (⨆ r, D.norm V p (F ∘ cut h) r) ≤ ⨆ r, D.norm W p F r :=
  iSup_le fun r => le_iSup (D.norm W p F) (V.J.inclusion h r)

/-- The spacetime measure of the smaller window is the restricted spacetime measure. -/
theorem vol_cut : (D.vol V).map (cut h) = (D.vol W).restrict {q | q.1.val ∈ V.J.carrier} := by
  have hs := time_measurable W.J V.J.connected.measurableSet
  have hs' : MeasurableSet {r : W.J | r.val ∈ V.J.carrier} :=
    measurable_subtype_coe V.J.connected.measurableSet
  have hc := cut_measurableEmbedding h
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  let G (r : W.J) : ℝ≥0∞ :=
    ∫⁻ x, F (r,x) * ENNReal.ofReal (D.n W (r,x)) ∂D.μ (D.time W r)
  have hl : (∫⁻ q, F q ∂(D.vol V).map (cut h)) = ∫⁻ r : V.J, G (V.J.inclusion h r) ∂V.dt := by
    rw [hc.lintegral_map]
    refine (D.lintegral_vol V (hF.comp hc.measurable)).trans (lintegral_congr fun r => ?_)
    exact lintegral_congr fun x =>
      congrArg (fun a => F (cut h (r,x)) * ENNReal.ofReal a) (D.n_cut h (r,x))
  rw [hl,← (inclusion_measurableEmbedding h).lintegral_map (μ := V.dt) G,Window.dt_cut h,
    ← lintegral_indicator hs',← lintegral_indicator hs,D.lintegral_vol W (hF.indicator hs)]
  refine lintegral_congr fun r => ?_
  by_cases hr : r.val ∈ V.J.carrier
  · rw [indicator_of_mem (show r ∈ {r : W.J | r.val ∈ V.J.carrier} from hr)]
    refine lintegral_congr fun x => ?_
    rw [indicator_of_mem (show (r,x) ∈ {q : W.J × Space | q.1.val ∈ V.J.carrier} from hr)]
  · rw [indicator_of_notMem (show r ∉ {r : W.J | r.val ∈ V.J.carrier} from hr)]
    refine ((lintegral_congr fun x => ?_).trans lintegral_zero).symm
    rw [indicator_of_notMem (show (r,x) ∉ {q : W.J × Space | q.1.val ∈ V.J.carrier} from hr),
      zero_mul]

section Norms

variable {E : Type*} [TopologicalSpace E] [ContinuousENorm E] (q p : ℝ≥0∞)

omit D in
/-- Time norms decrease under restriction of the interval. -/
theorem timeNorm_cut_le (F : W.J → ℝ≥0∞) :
    timeNorm V q (F ∘ V.J.inclusion h) ≤ timeNorm W q F := by
  have he := (inclusion_measurableEmbedding h).eLpNorm_map_measure (μ := V.dt) (g := F) (p := q)
  refine he.symm.trans_le ?_
  rw [Window.dt_cut h]
  exact eLpNorm_mono_measure F Measure.restrict_le_self

theorem mixed_cut_le {E : Type*} [ENorm E] (F : W.J × Space → E) :
    D.mixed V q p (F ∘ cut h) ≤ D.mixed W q p F := timeNorm_cut_le h q (D.norm W p F)

theorem total_cut (F : W.J × Space → E) : D.total V p (F ∘ cut h) =
    eLpNorm F p ((D.vol W).restrict {q | q.1.val ∈ V.J.carrier}) := by
  rw [← D.vol_cut h]
  exact ((cut_measurableEmbedding h).eLpNorm_map_measure).symm

theorem total_cut_le (F : W.J × Space → E) : D.total V p (F ∘ cut h) ≤ D.total W p F := by
  rw [D.total_cut h]
  exact eLpNorm_mono_measure F Measure.restrict_le_self

end Norms
end Framed

namespace Data

variable (D : Data S) (σ : Sign) (θ : Sphere) {f : W.J × Space → ℝ}

/-- The measure `n dt dA_t` of the whole level `w = c` over a window. -/
def level (W : Window S) (σ : Sign) (θ : Sphere) (c : ℝ) : Measure (W.J × Space) :=
  ((D.null W σ θ).nuL c).map Subtype.val

/-- The level measure of the smaller window is the restricted level measure. -/
theorem level_cut (c : ℝ) : (D.level V σ θ c).map (cut h) =
    (D.level W σ θ c).restrict {q | q.1.val ∈ V.J.carrier} := by
  have H : ∀ (G : BilinearField A (V.J × Space)) (n' : Coarea.NullSetting (V := Space) A G V.J
      (cutClock V.J) (fun _ => Space) slice (D.w V σ θ)),
      G = inducedField A A (cut h) (D.metric W) →
      ((n'.nuL c).map Subtype.val).map (cut h) =
        (D.level W σ θ c).restrict {q | q.1.val ∈ V.J.carrier} := by
    rintro _ n' rfl
    exact (cut_etale h).level_measure (D.null W σ θ) n' (cut_embedding h) h
      (fun _ => cut_mem_range h) c
  exact H _ (D.null V σ θ) (D.metric_cut h)

/-- The length of the section gradient restricts. -/
theorem screen_cut (hf : SmoothScalar A f) (q : V.J × Space) :
    (D.null V σ θ).angularLength (f ∘ cut h) q = (D.null W σ θ).angularLength f (cut h q) := by
  have H : ∀ (G : BilinearField A (V.J × Space)) (n' : Coarea.NullSetting (V := Space) A G V.J
      (cutClock V.J) (fun _ => Space) slice (D.w V σ θ)),
      G = inducedField A A (cut h) (D.metric W) →
      n'.angularLength (f ∘ cut h) q = (D.null W σ θ).angularLength f (cut h q) := by
    rintro _ n' rfl
    exact (cut_etale h).null_angularLength (D.null W σ θ) n' q hf
  exact H _ (D.null V σ θ) (D.metric_cut h)

/-- The generator restricts. -/
theorem generator_cut (q : V.J × Space) :
    mfderiv A A (cut h) q ((D.null V σ θ).L q) = (D.null W σ θ).L (cut h q) := by
  have H : ∀ (G : BilinearField A (V.J × Space)) (n' : Coarea.NullSetting (V := Space) A G V.J
      (cutClock V.J) (fun _ => Space) slice (D.w V σ θ)),
      G = inducedField A A (cut h) (D.metric W) →
      mfderiv A A (cut h) q (n'.L q) = (D.null W σ θ).L (cut h q) := by
    rintro _ n' rfl
    exact (cut_etale h).null_L (D.null W σ θ) n' q
  exact H _ (D.null V σ θ) (D.metric_cut h)

/-- The derivative along the generator restricts. -/
theorem ray_cut (hf : MDifferentiable A 𝓘(ℝ,ℝ) f) (q : V.J × Space) :
    mvfderiv A (f ∘ cut h) q ((D.null V σ θ).L q) =
      mvfderiv A f (cut h q) ((D.null W σ θ).L (cut h q)) :=
  ((cut_etale h).deriv hf q _).trans
    (congrArg (mvfderiv A f (cut h q)) (D.generator_cut h σ θ q))

end Data
end Curvature.ProductSlab
