import Search.F2.Lab27

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.all false

namespace SuperpermLowerBounds
namespace Auto
namespace F2

theorem s63345 : S 0 8 5 (-1) 50 a18348 := by lab - - - s49749 s49750 s49751
theorem s63346 : S 0 8 4 (-1) 50 a18349 := by lab - - s49749 s49750 s49751 s49752
theorem s63347 : S 0 7 4 (-1) 50 a18350 := by lab - - - s63344 s63345 s63346
theorem s63348 : S 0 6 4 0 50 a18351 := by lab - - - - s63342 s63347
theorem s63350 : S 0 7 5 0 50 a12589 := by lab - - - - s63340 s63341
theorem s63352 : S 0 8 6 0 50 a12571 := by lab - - - - s35875 s35876
theorem s63353 : S 0 8 5 0 50 a18352 := by lab - - - s63229 s63230 s63231
theorem s63354 : S 0 8 4 0 50 a18353 := by lab - - s63229 s63230 s63231 s63232
theorem s63355 : S 0 7 4 0 50 a18354 := by lab - - - s63352 s63353 s63354
theorem s63356 : S 0 8 3 0 50 a18355 := by lab - s63229 s63230 s63231 s63232 s63234
theorem s63357 : S 0 7 3 0 50 a18356 := by lab - - s63352 s63353 s63354 s63356
theorem s63358 : S 0 6 3 0 50 a18357 := by lab - - - s63350 s63355 s63357
theorem s63359 : S 1 9 3 0 50 a12751 := by lab - - - - - s35884
theorem s63360 : S 1 9 2 0 50 a18358 := by lab - - - - s49758 s49796
theorem s63361 : S 0 8 2 0 50 a18359 := by lab s63229 s63230 s63231 s63232 s63234 s63266 | - - - - s63359 s63360
theorem s63362 : S 0 7 2 0 50 a18360 := by lab - s63352 s63353 s63354 s63356 s63361
theorem s63363 : S 0 6 2 0 50 a18361 := by lab - - s63350 s63355 s63357 s63362
theorem s63364 : S 1 8 2 (-10) 40 a18362 := by lab - - - - s35924 s35944
theorem s63365 : S 1 10 1 (-10) 40 a18363 := by lab - - s35830 s35834 s35942 -
theorem s63366 : S 1 9 1 (-10) 40 a18364 := by lab - - - s35835 s35943 s63365
theorem s63367 : S 1 8 1 (-10) 40 a18365 := by lab - - - s35924 s35944 s63366
theorem s63368 : S 1 7 1 (-10) 40 a18366 := by lab - - - - s63364 s63367
theorem s63369 : S 1 6 1 0 40 a18367 := by lab - - - - - s63368
theorem s63370 : S 1 8 2 (-1) 40 a18362 := by lab - - - - s35924 s35944
theorem s63371 : S 1 10 1 (-1) 40 a18368 := by lab - - s49725 s49729 s49816 -
theorem s63372 : S 1 9 1 (-1) 40 a18369 := by lab - - - s49730 s49817 s63371
theorem s63373 : S 1 8 1 (-1) 40 a18370 := by lab - - - s49798 s49818 s63372
theorem s63374 : S 1 7 1 0 40 a18371 := by lab - - - - s63370 s63373
theorem s63375 : S 1 8 2 0 40 a18362 := by lab - - - - s35924 s35944
theorem s63376 : S 1 11 4 0 40 a12704 := by lab - - - - - s35767
theorem s63377 : S 1 13 5 0 40 a12682 := by lab - - - - s35559 s35571
theorem s63379 : S 2 18 4 0 40 a16304 := by lab - - - - s49494 s49678
theorem s63380 : S 1 17 4 0 40 a18372 := by lab - s62802 s62929 s62949 s63052 s63173 | - - - - - s63379
theorem s63381 : S 1 16 4 0 40 a18373 := by lab - s62804 s62805 s63010 s63015 s63380
theorem s63382 : S 1 15 4 0 40 a18374 := by lab - - s62826 s63011 s63016 s63381
theorem s63383 : S 1 14 4 0 40 a18375 := by lab - - - s62954 s63017 s63382
theorem s63384 : S 1 13 4 0 40 a18376 := by lab - - - s62975 s63018 s63383
theorem s63385 : S 1 14 3 0 40 a18377 := by lab - - s62954 s63017 s63382 -
theorem s63386 : S 1 13 3 0 40 a18378 := by lab - - s62975 s63018 s63383 s63385
theorem s63387 : S 1 12 3 0 40 a18379 := by lab - - - s63377 s63384 s63386
theorem s63388 : S 1 11 3 0 40 a18380 := by lab - - - - s63182 s63387
theorem s63389 : S 2 15 3 0 40 a12738 := by lab - - - - - s35930
theorem s63390 : S 2 15 2 0 40 a16382 := by lab - - - - s49805 s49810
theorem s63391 : S 1 14 2 0 40 a18381 := by lab - s62973 s63055 s63178 - - | - - - - s63389 s63390
theorem s63392 : S 2 14 2 0 40 a12745 := by lab - - - - s35931 s35937
theorem s63393 : S 1 13 2 0 40 a18382 := by lab - s62975 s63018 s63383 s63385 s63391 | - - - - - s63392
theorem s63394 : S 1 12 2 0 40 a18383 := by lab - - s63377 s63384 s63386 s63393
theorem s63395 : S 1 11 2 0 40 a18384 := by lab - - - s63182 s63387 s63394
theorem s63396 : S 1 10 2 0 40 a18385 := by lab - - - s63376 s63388 s63395
theorem s63397 : S 1 10 1 0 40 a18386 := by lab - - s63376 s63388 s63395 -
theorem s63398 : S 1 9 1 0 40 a18387 := by lab - - - s63214 s63396 s63397
theorem s63399 : S 1 8 1 0 40 a18388 := by lab - - - s63267 s63268 s63398
theorem s63400 : S 1 10 0 0 40 a18389 := by lab - s63376 s63388 s63395 - -
theorem s63401 : S 1 9 0 0 40 a18390 := by lab - - s63214 s63396 s63397 s63400
theorem s63402 : S 1 8 0 0 40 a18391 := by lab - - s63267 s63268 s63398 s63401
theorem s63403 : S 1 7 0 0 40 a18392 := by lab - - - s63375 s63399 s63402
theorem s63404 : S 1 6 0 0 40 a18393 := by lab - - - - s63374 s63403
theorem s63405 : S 0 5 0 0 40 a18394 := by lab s63337 s63348 s63358 s63363 - - | - - - - s63369 s63404
theorem s63406 : S 0 4 0 0 30 a18395 := by lab - s63304 s63305 s63306 s63307 s63405
theorem s63407 : S 0 3 0 0 20 a18396 := by lab - - s63296 s63297 s63298 s63406
theorem s63408 : S 0 2 0 0 10 a18397 := by lab - - - s63294 s63295 s63407
theorem s63409 : S 0 1 0 0 0 a18398 := by lab - - - s49882 s63293 s63408

end F2
end Auto
end SuperpermLowerBounds
