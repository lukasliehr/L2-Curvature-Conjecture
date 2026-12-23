import Curvature.ProductSlab.Exterior
import Curvature.Strategy.PrefixWaves.Lengths
import Curvature.Strategy.Provisional.Ordinary.ScalarFaces
import Curvature.Strategy.Provisional.WaveFlux.Level

/-!
# The multiplier bound for wave data

For item 4 of `st:fd152-2:wave-data`. A test on the labelled product is a smooth function φ on the
closed slab. The size `D(φ)` of the scalar premise is at most the multiplier norm of the test, since
every nonempty full level is a face and an empty level has measure zero, and since the slice norms
agree. Each contraction `∑_j (A_j)_{αγ} e_jφ` of the lowered entries is bounded by the length of
the array over `α < γ`, by skewness. Thus the scalar premise gives the multiplier bound with the
same constant for all ordered pairs.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.PrefixWaves

open Angular (Space Sphere)
open Angular.Frequency (Sign)
open Atoms (Test)
open Optical.Lapse (slab)
open Optical.Lapse.Framed (len)
open Optical.NormalData (Event)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock)
open Optical.PhaseSlab (slabVolume)
open Initial.Annulus (CutoffInput Parameters)
open ProductSlab (Window gradLen ext ext_incl ext_smooth)
open Provisional

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

variable {S d : ℝ} (G : Geometry S d) (W : Window S) {φ : Event → ℝ}

/-- The length of the spatial frame derivatives of a function on the slab. -/
theorem labelled_grad (hφ : ContDiffOn ℝ ∞ φ (slab S)) (q : W.J × Space) :
    gradLen (G.labelled.setting W) (φ ∘ incl) q = len (G.ds φ) (incl q) :=
  congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => congrArg (· ^ 2)
    (labelled_deriv G W q hφ i.succ))

theorem contraction_eq (hφ : ContDiffOn ℝ ∞ φ (slab S)) (α γ : Fin 4) (q : W.J × Space) :
    G.labelled.contraction W α γ (φ ∘ incl) q =
      ∑ j : Fin 3, G.conn j.succ α γ (incl q) * G.ds φ j (incl q) :=
  Finset.sum_congr rfl fun j _ => congrArg₂ (· * ·) (labelled_conn G W q j.succ α γ)
    (labelled_deriv G W q hφ j.succ)

/-- Every lowered contraction is bounded by the length of the independent entries. -/
theorem contraction_le (hφ : ContDiffOn ℝ ∞ φ (slab S)) (α γ : Fin 4) (q : W.J × Space) :
    |G.labelled.contraction W α γ (φ ∘ incl) q| ≤ len (G.transportArray φ) (incl q) := by
  have hz := incl_slab W q
  have h (a : Pair) : |G.transportArray φ a (incl q)| ≤ len (G.transportArray φ) (incl q) :=
    ProductSlab.abs_le_length (fun a => G.transportArray φ a (incl q)) a
  rw [contraction_eq G W hφ]
  rcases lt_trichotomy α γ with hlt | rfl | hlt
  · exact h ⟨(α,γ),hlt⟩
  · have h₀ : ∑ j : Fin 3, G.conn j.succ α α (incl q) * G.ds φ j (incl q) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [G.conn_diag hz,zero_mul]
    rw [h₀,abs_zero]
    exact Optical.Lapse.Framed.len_nonneg _ _
  · have h₁ : ∑ j : Fin 3, G.conn j.succ α γ (incl q) * G.ds φ j (incl q) =
        -G.transportArray φ ⟨(γ,α),hlt⟩ (incl q) := by
      rw [Geometry.transportArray,← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [G.conn_skew hz j.succ α γ,neg_mul]
      rfl
    rw [h₁,abs_neg]
    exact h _

/-- The slice norms in the size `D(φ)` are those of the labelled product. -/
theorem slice_size (hφ : ContDiffOn ℝ ∞ φ (slab S)) (r : G.labelled.full.J) :
    eLpNorm (fun x => len (G.ds φ) (r.val,x)) 2 (G.leaf r.val) =
      G.labelled.norm G.labelled.full 2 (gradLen (G.labelled.setting G.labelled.full) (φ ∘ incl))
        r := (labelled_norm G G.labelled.full (labelled_grad G G.labelled.full hφ) 2 r).symm

/-- The level `u_σ = c` of the product is the level `-σu_σ = -c` of the labelled product. -/
theorem face_level (σ : Sign) (θ : Sphere) (c : ℝ) : G.phases.face σ θ (σ.val*c) =
    (G.labelled.level G.labelled.full σ θ (-c)).map (G.labelled.into G.labelled.full) := by
  rw [WaveFlux.level_into G.labelled.full σ θ (-c) G,neg_neg]
  refine (Measure.restrict_univ.symm).trans (congrArg _ (eq_univ_of_forall fun q => ?_).symm)
  exact q.1.property

/-- The length of the section gradient on a window is the one on the product. -/
theorem screen_into (D : ProductSlab.Data S) {σ : Sign} {θ : Sphere}
    (n : Coarea.NullSetting (V := Space) A D.G D.J (cutClock D.J) (fun _ => Space) slice
      (Coarea.oriented σ.val (D.u σ θ))) {f : D.J × Space → ℝ} (hf : SmoothScalar A f)
    (q : W.J × Space) : (D.null W σ θ).angularLength (f ∘ D.into W) q =
      n.angularLength f (D.into W q) := (D.etale W).null_angularLength n (D.null W σ θ) q hf

/-- The norm of `d_Pφ` on a full signed level, in the labelled product. -/
theorem level_size (hφ : Optical.Slab.Smooth (Icc 0 S) φ) (σ : Sign) (θ : Sphere) (c : ℝ) :
    bulkNorm G.transported σ θ c S 2 (gradField G.transported σ θ φ) =
      eLpNorm ((G.labelled.null G.labelled.full σ θ).angularLength (φ ∘ incl)) 2
        (G.labelled.level G.labelled.full σ θ (-c)) := by
  refine (level_gradient G.phases G.time G.vacuum G.maximal σ θ hφ.smooth c).symm.trans ?_
  rw [face_level]
  have hm := ProductSlab.cut_measurableEmbedding (G.labelled.le G.labelled.full)
  refine hm.eLpNorm_map_measure.trans ?_
  exact congrArg (fun F => eLpNorm F 2 (G.labelled.level G.labelled.full σ θ (-c)))
    (funext fun q => (screen_into G.labelled.full G.labelled (G.phases.signed σ θ).null
      (smooth_scalar hφ) q).symm)

/-- An empty level has measure zero. -/
theorem level_empty (D : ProductSlab.Data S) {σ : Sign} {θ : Sphere} {c : ℝ}
    (h : ∀ q, D.w W σ θ q ≠ c) : D.level W σ θ c = 0 := by
  haveI : IsEmpty (Coarea.Sheet (D.w W σ θ) c) := ⟨fun q => h q.val q.property⟩
  rw [ProductSlab.Data.level,Measure.eq_zero_of_isEmpty ((D.null W σ θ).nuL c),Measure.map_zero]

/-- The norm over a full level is at most the supremum over the faces. A nonempty level is a face,
and an empty level has measure zero. -/
theorem level_le (D : ProductSlab.Data S) (f : D.full.J × Space → ℝ) (σ : Sign) (θ : Sphere)
    (c : ℝ) : eLpNorm ((D.null D.full σ θ).angularLength f) 2 (D.level D.full σ θ c) ≤
      ⨆ H : ProductSlab.Face D D.full, H.norm 2 (H.screen f) := by
  by_cases hn : ∃ q : D.full.J × Space, D.w D.full σ θ q = c
  · obtain ⟨q,hq⟩ := hn
    let H : ProductSlab.Face D D.full := ⟨σ,θ,c,0,S,D.pos,Subset.rfl,⟨q,hq,q.1.property⟩⟩
    refine le_trans (le_of_eq ?_) (le_iSup (fun H : ProductSlab.Face D D.full =>
      H.norm 2 (H.screen f)) H)
    have hm : H.measure = D.level D.full σ θ c := by
      rw [ProductSlab.Face.measure_eq]
      refine (congrArg _ (eq_univ_of_forall fun q => ?_)).trans Measure.restrict_univ
      exact q.1.property
    rw [ProductSlab.Face.norm,hm]
    rfl
  · push Not at hn
    rw [level_empty D.full D hn,eLpNorm_measure_zero]
    exact zero_le

theorem face_size (hφ : Optical.Slab.Smooth (Icc 0 S) φ) (σ : Sign) (θ : Sphere) (c : ℝ) :
    bulkNorm G.transported σ θ c S 2 (gradField G.transported σ θ φ) ≤
      ⨆ H : ProductSlab.Face G.labelled G.labelled.full, H.norm 2 (H.screen (φ ∘ incl)) :=
  (level_size G hφ σ θ c).trans_le (level_le G.labelled (φ ∘ incl) σ θ (-c))

/-- The size `D(φ)` of the scalar premise is at most the multiplier norm of the test. -/
theorem testSize_le (hφ : Optical.Slab.Smooth (Icc 0 S) φ) :
    G.testSize φ ≤ G.labelled.multiplierNorm G.labelled.full (φ ∘ incl) := by
  refine add_le_add (iSup_le fun σ => iSup_le fun θ => iSup_le fun c => face_size G hφ σ θ c)
    (iSup₂_le fun t ht => ?_)
  exact (slice_size G hφ.smooth ⟨t,ht⟩).trans_le (le_iSup (fun r => G.labelled.norm G.labelled.full
    2 (gradLen (G.labelled.setting G.labelled.full) (φ ∘ incl)) r) ⟨t,ht⟩)

section Inputs

variable {c : Extension.Classical.Choices} {A₀ : Extension.Classical.Setup c} {p : Parameters A₀}
    {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold} {Λ β : ℝ} {z : Sizes}
    (I : Inputs P D hs S d z)

/-- The norm of a contraction in `L²(dV)` is at most the norm of the independent entries. -/
theorem contraction_total (hc : Compared I.toFramed Λ) (hφ : ContDiffOn ℝ ∞ φ (slab S))
    (α γ : Fin 4) : I.labelled.total I.labelled.full 2
      (I.labelled.contraction I.labelled.full α γ (φ ∘ incl)) ≤ I.toGeometry.transportSize φ := by
  let W := I.labelled.full
  let F := len (I.toGeometry.transportArray φ)
  have h₁ : I.labelled.total W 2 (I.labelled.contraction W α γ (φ ∘ incl)) ≤
      eLpNorm (F ∘ incl) 2 (I.labelled.vol W) :=
    eLpNorm_mono_real fun q => contraction_le I.toGeometry W hφ α γ q
  have h₂ : eLpNorm (F ∘ incl) 2 (I.labelled.vol W) =
      eLpNorm F 2 ((I.labelled.vol W).map incl) :=
    ((WaveFlux.incl_measurableEmbedding W.J).eLpNorm_map_measure).symm
  rw [WaveFlux.vol_map I hc W] at h₂
  exact h₁.trans (h₂.trans_le (eLpNorm_mono_measure F Measure.restrict_le_self))

/-- Item 4 of the wave data. The scalar premise with a positive constant gives the multiplier bound
of the labelled product with the same constant, for every ordered pair and every test. -/
theorem multiplier_bound (hc : Compared I.toFramed Λ) (h : I.toGeometry.ScalarPremise β)
    (hβ : 0 < β) (α γ : Fin 4) {f : I.labelled.full.J × Space → ℝ} (hf : Test A f) :
    I.labelled.total I.labelled.full 2 (I.labelled.contraction I.labelled.full α γ f) ≤
      ENNReal.ofReal β * I.labelled.multiplierNorm I.labelled.full f := by
  have hφ : Optical.Slab.Smooth (Icc 0 S) (ext f) := ext_smooth hf.smooth
  have he : ext f ∘ incl = f := funext (ext_incl f)
  have hd := (contraction_total I hc hφ.smooth α γ).trans ((h.extended hβ hφ).trans
    (mul_le_mul_right (testSize_le I.toGeometry hφ) _))
  rwa [he] at hd

end Inputs

end Curvature.Strategy.PrefixWaves
